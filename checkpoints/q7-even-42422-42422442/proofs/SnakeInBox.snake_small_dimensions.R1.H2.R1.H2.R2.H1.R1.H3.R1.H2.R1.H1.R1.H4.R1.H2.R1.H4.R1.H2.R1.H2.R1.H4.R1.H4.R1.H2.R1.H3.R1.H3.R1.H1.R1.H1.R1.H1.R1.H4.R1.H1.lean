import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 8781397853597086302220) (lf 57349)) (node (lf 3288686605) (lf 1135014319085289502) (lf 8560136020396645777450) (lf 3288686605)) (node (lf 8412670170696942895236) (lf 1144046255204073500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1062965519663857672) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490266249) (lf 3244301) (lf 8781397854696597929998) (lf 13490266249)) (node (lf 32439284441139) (lf 136350717116456) (lf 140753863868464) (lf 32439284441139)) (node (lf 130305886871749) (lf 8855392005370522796062) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 950357389050527782) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295670933) (lf 3342661) (lf 8707908119275567382548) (lf 14295670933)) (node (lf 105015642841255) (lf 138551887888456) (lf 8560226103384309628990) (lf 105015642841255)) (node (lf 696403) (lf 1135002771930955822) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 17181696056) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 125356406513796) (lf 3342709) (lf 9003074047650059616292) (lf 125356406513796)) (node (lf 35738356146207) (lf 1144009971319816220) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 864791190456238134) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 74770549178376) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1089541) (lf 14093884496544365527102) (lf 846753699786522636) (lf 1089541)) (node (lf 7315169293) (lf 1144030866671910996) (lf 9003074050948594499626) (lf 7315169293)) (node (lf 48933166948361) (lf 8855220868584682405918) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1062965519932293132) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3440927) (lf 7010609502809062080526) (lf 1155085)) (node (lf 31339638579221) (lf 100067638165556) (lf 8707800049377184710706) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 810740298346299432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 1004406082405629994) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14563844233) (lf 3293521) (lf 765702099828031524) (lf 14563844233)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002018649834406036) (lf 9298276001523035996206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 1044957721847988286) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 127005875298439) (lf 3539325) (lf 140748628820006) (lf 127005875298439)) (node (lf 140200686117047) (lf 927841584031383580) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 109957605818426) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 7674728314962298044424) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221601413) (lf 141304359002353) (lf 1062926485121597452) (lf 13221601413)) (node (lf 61026049810447) (lf 14227767324) (lf 130849266139184) (lf 61026049810447)) (node (lf 8560262142083443769540) (lf 7527091324072197799966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 116008409301012) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 96217938911371) (lf 3178801) (lf 1153011674492731412) (lf 96217938911371)) (node (lf 64325524299797) (lf 113261912113206) (lf 1071961172301299768) (lf 64325524299797)) (node (lf 131405666967695) (lf 7527172394363048755240) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 122608163455024) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 4093878285) (lf 3375457) (lf 1044925280483147812) (lf 4093878285)) (node (lf 35738222026781) (lf 819741997224149020) (lf 35738222026781) (lf 35738222026781)) (node (lf 1728711) (lf 9150449850652492824628) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 1071986468652433516) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727112241161) (lf 13087719478) (lf 1153025969352065062) (lf 57727112241161)) (node (lf 4362592313) (lf 927847081589604380) (lf 4362592313) (lf 4362592313)) (node (lf 6510288977) (lf 9150539929242110165056) (lf 6510288977) (lf 6510288977)) (node (lf 1153058410315284712) (lf 8781289767206029213708) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 8707800028486463782924) (lf 11208417415)) (node (lf 1071961176664260774) (lf 10603986974) (lf 1044942872669356080) (lf 1071961176664260774)) (node (lf 15772246155) (lf 1144001175226892318) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 1004407181514620964) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 3359035) (lf 1098959680723877908) (lf 12013723795)) (node (lf 1098981675319574676) (lf 17046683706) (lf 8707718990081450033212) (lf 1098981675319574676)) (node (lf 62128917192783) (lf 6715425586424339398702) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735727) (lf 950363986925699122) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6510092317) (lf 3195245) (lf 1098968476816965668) (lf 6510092317)) (node (lf 68723570810909) (lf 92365419511836) (lf 68723570810909) (lf 68723570810909)) (node (lf 14564368585) (lf 954862083492184116) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 6125057697579801018376) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 127554691580068) (lf 107212987154460) (lf 1071950177184907306) (lf 127554691580068)) (node (lf 1663171) (lf 1135019264605519900) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1080980466318442580) (lf 1925315) (lf 1925315)) (node (lf 68727329366077) (lf 738667308461096972) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 765688906225369100) (lf 77978150488493595035746308)) (node (lf 7315218469) (lf 107214598307894) (lf 1153024870108856362) (lf 7315218469)) (node (lf 4899528711) (lf 7084306415907579953182) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 950350790235832332) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3244303) (lf 7010528438015769264142) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 100067235512366) (lf 1062947375842525234) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 1134993975838244894) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 1004407181648838694) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691241495) (lf 3195211) (lf 8781713109969049321492) (lf 3691241495)) (node (lf 1107989974220161174) (lf 13690994764) (lf 8707800059272789360708) (lf 1107989974220161174)) (node (lf 1728659) (lf 9298023799943902789678) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1004417078730031164) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88858040197222780681601030) (lf 3424633) (lf 765703199339659302) (lf 88858040197222780681601030)) (node (lf 34638576148511) (lf 900818886352863260) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 9371864823832450269238) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 1062924286098276360) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630585349) (lf 141304358985967) (lf 1044912086343614476) (lf 4630585349)) (node (lf 26941189349415) (lf 1135039060579942512) (lf 846774590507466800) (lf 26941189349415)) (node (lf 99135164195684672269221896) (lf 810734798238023710) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 116008006582286) (lf 15503777959) (lf 15503777959))) (node (node (lf 112159649513604) (lf 3260709) (lf 1153024868229808142) (lf 112159649513604)) (node (lf 64325524299827) (lf 112162266251316) (lf 1153049059901898802) (lf 64325524299827)) (node (lf 61028331806795) (lf 7600878305864728363048) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091621) (lf 1004417077522071594) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118757323341960) (lf 3424597) (lf 7010528450110397169700) (lf 118757323341960)) (node (lf 11511308769138242388008) (lf 16643981408) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 729159) (lf 819754094670823476) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 140752455188542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1035927981128999046) (lf 3441023) (lf 855775192826708006) (lf 1035927981128999046)) (node (lf 105015642808479) (lf 1144014369366392860) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369885) (lf 131948912312378) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077753) (lf 8781587002582412951560) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1006706695) (lf 141304358904001) (lf 7231970430594467725324) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 16912449564) (lf 882808885621522480) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 9150404802561591132190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 950352990869733412) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113810124955783) (lf 3277107) (lf 765693304271880212) (lf 113810124955783)) (node (lf 103915996995749) (lf 136351656640566) (lf 1062963868517138488) (lf 103915996995749)) (node (lf 131405532684431) (lf 7822338313941447966760) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 122609505796144) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 4228112399) (lf 3490145) (lf 140748494602276) (lf 4228112399)) (node (lf 68723570860085) (lf 86867861291036) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826967) (lf 7822320306140008218676) (lf 1826967) (lf 1826967)) (node (lf 66528306159701) (lf 140753864745076) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 31338833158153) (lf 13087801408) (lf 1153049059096592422) (lf 31338833158153)) (node (lf 4362575921) (lf 1135012667535654940) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 1135012667535917120) (lf 942183) (lf 942183)) (node (lf 1153058410180968664) (lf 666609713886167052) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1188972292462395396) (lf 3318163) (lf 9003056020057410568204) (lf 1188972292462395396)) (node (lf 3288719401) (lf 139648580960286) (lf 1044949469739221040) (lf 3288719401)) (node (lf 44535388921869) (lf 9150449838557864919070) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835670185) (lf 1044957720103157796) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190509587) (lf 3522875) (lf 8707664924895688933396) (lf 46731190509587)) (node (lf 34638441930803) (lf 116561118134336) (lf 1153029269363392572) (lf 34638441930803)) (node (lf 62128917192777) (lf 7822230230848925761582) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 1099000916571226162) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 417827) (lf 3285391) (lf 7674692301558441803812) (lf 417827)) (node (lf 138551351550132) (lf 1144006672784883740) (lf 138551351550132) (lf 138551351550132)) (node (lf 1777865) (lf 9371900851529957670964) (lf 1777865) (lf 1777865)) (node (lf 134706483601589) (lf 1153011673687425032) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400875) (lf 107215269134364) (lf 6936777505910978658346) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 1135020364117164060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 9298239993616737894484) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050138345532) (lf 8560027917512914272268) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597573) (lf 9445872513900345131196) (lf 7674611223571009454092) (lf 1597573)) (node (lf 4094042149) (lf 1144021520621748288) (lf 1153025969620500522) (lf 4094042149)) (node (lf 15503843527) (lf 9297915704756752678942) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 122604942131212) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3227925) (lf 846754799298150414) (lf 11476770955)) (node (lf 100067639189650) (lf 112161863598126) (lf 7674692309255023198258) (lf 100067639189650)) (node (lf 130306960629957) (lf 9372062969021915398174) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1098994318696153126) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237127) (lf 3490125) (lf 6272640672762163413028) (lf 1237127)) (node (lf 31339772813353) (lf 139651667968076) (lf 8707908152260916215888) (lf 31339772813353)) (node (lf 102762089264516544363790356) (lf 9150503890549486485550) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1062972120223285308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100617059377319) (lf 3187075) (lf 8707628905994274553894) (lf 100617059377319)) (node (lf 69823216705567) (lf 1080962874132037660) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 1144014369366736950) (lf 2056347) (lf 2056347)) (node (lf 8523800631) (lf 846751500763332616) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 140204578889919) (lf 140746883989516) (lf 4630683653)) (node (lf 26941189316623) (lf 11677319196) (lf 1071954575231434800) (lf 26941189316623)) (node (lf 110514274869385) (lf 810734800788160542) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 1004417075643023374) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13691363460) (lf 3211559) (lf 1153052356020912142) (lf 13691363460)) (node (lf 33538930286629) (lf 131953475846196) (lf 1153055656971763762) (lf 33538930286629)) (node (lf 61028197556239) (lf 864783491727310888) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167116) (lf 1071979318270083114) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080612379) (lf 3424599) (lf 8781415881189735350308) (lf 2080612379)) (node (lf 94905178124558541550665770) (lf 138554572243056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 974919) (lf 900818886352912436) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 1062965524495695952) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31338833174565) (lf 286748) (lf 7674692302657953431590) (lf 31338833174565)) (node (lf 864796144030826654) (lf 116553870163996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 138553297895628) (lf 7600959383852160712768) (lf 138553297895628) (lf 138553297895628)) (node (lf 13872496543862660726840) (lf 5460875833932270125068) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4764852231) (lf 141303956250817) (lf 8781496932788888633356) (lf 4764852231)) (node (lf 105015105904783) (lf 98966650126366) (lf 1071960072789655600) (lf 105015105904783)) (node (lf 7181279307) (lf 900806791725006878) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915977) (lf 122606552743972) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394254614662) (lf 3359031) (lf 1153014973027663892) (lf 927828394254614662)) (node (lf 134702322573477) (lf 13422362682) (lf 1099005860212703288) (lf 134702322573477)) (node (lf 8781650092566125265038) (lf 9371873823335123632168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332299202606) (lf 129757338239024) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 999886538786652302) (lf 3195235) (lf 8707664933691781955620) (lf 999886538786652302)) (node (lf 4362575925) (lf 1144001175226662940) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002143725928598) (lf 9371846808334429126708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306045013) (lf 630578717843881992) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 57728186064937) (lf 14228676692) (lf 801734195516145706) (lf 57728186064937)) (node (lf 12953567420) (lf 109957605818396) (lf 12953567420) (lf 12953567420)) (node (lf 1892581) (lf 9298276011418640646208) (lf 1892581) (lf 1892581)) (node (lf 8523833403) (lf 7674512144379207122956) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1188989886728839174) (lf 3178761) (lf 1153052355886694412) (lf 1188989886728839174)) (node (lf 62125695688745) (lf 11274764328) (lf 1071984262045827120) (lf 62125695688745)) (node (lf 59928820162573) (lf 900806793335734302) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 1098994318561935396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182981059645083369476) (lf 3440961) (lf 1062930883168108564) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 138551351017536) (lf 8707908141265799938108) (lf 34638441930791)) (node (lf 132505178595533) (lf 819750793585803310) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017710) (lf 122608297689144) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99517145063557) (lf 3408241) (lf 9002857874867945439268) (lf 99517145063557)) (node (lf 1564735) (lf 864786790262095900) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1144013269855109172) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 7010510420318724866056) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 129204361715851) (lf 131954482479132) (lf 846770192461004842) (lf 129204361715851)) (node (lf 112713432342661) (lf 1117009263874179100) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 950352988990685192) (lf 7315693637) (lf 7315693637)) (node (lf 141304224768237) (lf 1153011673955860492) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204363) (lf 9445872510601273245884) (lf 9002776796880513089548) (lf 1204363)) (node (lf 7315365937) (lf 1135019269370642508) (lf 8707908131370195288106) (lf 7315365937)) (node (lf 1646665) (lf 7084333437505344225310) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 950362884863918092) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3391773) (lf 140747018207246) (lf 13624270987)) (node (lf 133053122240658) (lf 131953073193006) (lf 1153024870645727282) (lf 133053122240658)) (node (lf 8707854109071898132676) (lf 783718700582027304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 122606955397162) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546503) (lf 3490127) (lf 7010510435711887654948) (lf 10671546503)) (node (lf 66524279136297) (lf 138552290541646) (lf 1153051260938453072) (lf 66524279136297)) (node (lf 134705007206549) (lf 1080959575597514798) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312604388730732592) (lf 140750105501756) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 127005875314855) (lf 3416479) (lf 855775192826642470) (lf 127005875314855)) (node (lf 69823216607263) (lf 100059450884124) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 1080969471201902650) (lf 6510321741) (lf 6510321741)) (node (lf 16712130743) (lf 7674692286165279014920) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 9445881521099197104318) (lf 9002812825677532119052) (lf 11074084997)) (node (lf 34637770743847) (lf 12885426204) (lf 104457765847088) (lf 34637770743847)) (node (lf 114912455598217) (lf 9371756724247253647390) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 950349691261059092) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3326247) (lf 738671706507608084) (lf 43433863667727)) (node (lf 64325255864357) (lf 12214288438) (lf 1062952873400696888) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 7527136365566029725736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 122607492284464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671579275) (lf 3391835) (lf 90163711967268) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 139654889193596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827033) (lf 1116991671687921716) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 1062977069569114216) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786663433) (lf 13087522846) (lf 9002857875967457067046) (lf 26940786663433)) (node (lf 1144019320927797406) (lf 138546787074076) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 778271) (lf 918839883542921280) (lf 778271) (lf 778271)) (node (lf 141303956300009) (lf 639588116121894924) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 11208302727) (lf 1157564758855909568) (lf 9002866868873060663308) (lf 11208302727)) (node (lf 131404458746023) (lf 109961766567966) (lf 1062953972912341040) (lf 131404458746023)) (node (lf 15772262603) (lf 86867861520414) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 122606552809508) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422724115) (lf 3178809) (lf 855765297221992468) (lf 3422724115)) (node (lf 134702859460757) (lf 786490) (lf 140753863868472) (lf 134702859460757)) (node (lf 53331750412365) (lf 1080956277062631464) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 17181597744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8191210140077751713934) (lf 3178857) (lf 855774093315080228) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 92362869375004) (lf 8389140541) (lf 8389140541)) (node (lf 8120901717) (lf 8855355988668131672116) (lf 8120901717) (lf 8120901717)) (node (lf 112434676557187077582389300) (lf 8781280757807751200776) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 128104447402149) (lf 16107724912) (lf 882798990016774186) (lf 128104447402149)) (node (lf 565315) (lf 1144024264971190300) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 954873078608461896) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 6125057699778824273932) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 110512261111943) (lf 3293449) (lf 8707601871202370748430) (lf 110512261111943)) (node (lf 7583834161) (lf 113260972589096) (lf 1099008059235991600) (lf 7583834161)) (node (lf 100344827939109294114947084) (lf 9298077834343338311710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 950352991003951142) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 3195205) (lf 8707709960891962720276) (lf 14295408787)) (node (lf 93694038668630720082395158) (lf 116561655005256) (lf 1153051259596275772) (lf 93694038668630720082395158)) (node (lf 114912791199944) (lf 9297978763947629002798) (lf 114912791199944) (lf 114912791199944)) (node (lf 9372022478413690945710) (lf 129756532932664) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 98967322140804) (lf 3506545) (lf 8707800041680603316260) (lf 98967322140804)) (node (lf 69823350956091) (lf 95663954444316) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 100062001053750) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 7674611221371986198536) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15704875146) (lf 107212987383838) (lf 140748897321002) (lf 15704875146)) (node (lf 125908377182341) (lf 138546787385372) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 950373879711924232) (lf 15906709733) (lf 15906709733)) (node (lf 139105067180221) (lf 6936723446222775697420) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 90117) (lf 141304224653501) (lf 1153012773467504652) (lf 90117)) (node (lf 7315267627) (lf 1144021519413788718) (lf 8707709972986590625834) (lf 7315267627)) (node (lf 8412670172895966150788) (lf 1135043453861691420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 950340894631034892) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3293453) (lf 1153012773601722382) (lf 900812293645844612)) (node (lf 32439284424723) (lf 138549740404776) (lf 846774590507515954) (lf 32439284424723)) (node (lf 130305886871693) (lf 9150539910550412492830) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 116009617260582) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283269) (lf 3424585) (lf 8781695095570539806740) (lf 117110136283269)) (node (lf 105015642742935) (lf 139651399532616) (lf 8707908142365311565886) (lf 105015642742935)) (node (lf 1745107) (lf 7379562416274619760686) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 950363987596787772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1368103) (lf 3252619) (lf 1153051257985663012) (lf 1368103)) (node (lf 69823350956079) (lf 819754091852234780) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056415) (lf 9298023804341949300790) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618382004) (lf 846751500763267080) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 872488965) (lf 14093884494345342271550) (lf 855760899175481356) (lf 872488965)) (node (lf 7315365901) (lf 131954482479200) (lf 1153051258388316202) (lf 7315365901)) (node (lf 57729259970569) (lf 9150368773764572102686) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1098994316951322636) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167620109) (lf 3490079) (lf 8707709957593427836942) (lf 5167620109)) (node (lf 64325255864371) (lf 12080070708) (lf 1153035865762168882) (lf 64325255864371)) (node (lf 8707854109071898083468) (lf 8855247895680004816936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 950363986388828202) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10067542152) (lf 3342673) (lf 6567806592340562624548) (lf 10067542152)) (node (lf 11511056563710617616424) (lf 138552693194836) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9002984002601856041108) (lf 9372062977818008420398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1062965523287736382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819750800968704134) (lf 3359103) (lf 801731996895559718) (lf 819750800968704134)) (node (lf 106115691307167) (lf 100062001020956) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820701) (lf 1080973869248479290) (lf 6241820701) (lf 6241820701)) (node (lf 16577781943) (lf 8707745983091911983112) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 141304359002305) (lf 1098955282677432332) (lf 11074183301)) (node (lf 34637770711055) (lf 786460) (lf 134148203675696) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 7600878300367170224158) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 950362885400789012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3211569) (lf 6936723450620822208532) (lf 113810124955787)) (node (lf 64324987297813) (lf 116560447045686) (lf 1098982770468175928) (lf 64324987297813)) (node (lf 131405532717255) (lf 900812290893873192) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574767) (lf 122608297689136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537050976269) (lf 3408225) (lf 1062939679261065252) (lf 33537050976269)) (node (lf 68723839311931) (lf 86865311154204) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023635) (lf 9298023803242437673012) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 1099008065611399276) (lf 16846315699) (lf 16846315699))) (node (node (lf 31339370061861) (lf 1597498) (lf 8707745999584586399782) (lf 31339370061861)) (node (lf 4362592305) (lf 105559559241756) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 9298113881832055013440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153058410315284696) (lf 6051198665889813790732) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 8781587004781436207116) (lf 13356032135)) (node (lf 1071952929991475342) (lf 131951999451166) (lf 1062957271447273520) (lf 1071952929991475342)) (node (lf 8634004080183119200394) (lf 7379562407478526738462) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 950367284521107492) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 3391803) (lf 140747420860436) (lf 12013756563)) (node (lf 1098977826827436180) (lf 109964048269376) (lf 9002866895261339729980) (lf 1098977826827436180)) (node (lf 53331750395977) (lf 810743594331045934) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191861423) (lf 1062965522482430002) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 303139) (lf 3309933) (lf 140748494667812) (lf 303139)) (node (lf 8389107741) (lf 1080956277062172700) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 8855392017465150701620) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320629) (lf 738665108900970504) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1044928033423917192) (lf 107214463729692) (lf 1098971775351783466) (lf 1044928033423917192)) (node (lf 1613893) (lf 1144026463994478620) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1117009263874277460) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 6936714439023520940044) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1106053) (lf 139104664395965) (lf 6936741460621285212172) (lf 1106053)) (node (lf 4093992973) (lf 107215269134394) (lf 8560145027595900534826) (lf 4093992973)) (node (lf 13893181639) (lf 7600815249972386922526) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 950352989259120652) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3293455) (lf 8707628892800135020558) (lf 5033517067)) (node (lf 100617462112403) (lf 11677417518) (lf 1098976173398360114) (lf 100617462112403)) (node (lf 130306960662733) (lf 9150666011339979096094) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 950367284655325222) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691175943) (lf 3244363) (lf 9003074038853966594068) (lf 3691175943)) (node (lf 1107986125593821334) (lf 131955086458956) (lf 1153035866970128452) (lf 1107986125593821334)) (node (lf 1744981) (lf 900815589428756526) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1044951124644003900) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811120685952419553314) (lf 3449251) (lf 6567806593440074252326) (lf 88859811120685952419553314)) (node (lf 69823216705591) (lf 918833285130780700) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 954863183003811894) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1071931485487235080) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 141304358985919) (lf 1062926485121531916) (lf 1409392645)) (node (lf 26941189349391) (lf 1144052856904466556) (lf 855781789896425520) (lf 26941189349391)) (node (lf 99135754527523827993837576) (lf 7084360459103108497438) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 116008006647822) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112159649513604) (lf 3309861) (lf 8707745986390446866446) (lf 112159649513604)) (node (lf 29140480991253) (lf 113261777895476) (lf 8781713126461723738162) (lf 29140480991253)) (node (lf 44535523139599) (lf 819747497601056808) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057823949) (lf 1044951123436044330) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14496743560) (lf 3490133) (lf 7674611236765148987428) (lf 14496743560)) (node (lf 33539064487979) (lf 16912449632) (lf 33539064487979) (lf 33539064487979)) (node (lf 974937) (lf 9150404814656219037748) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 1062965523690389572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1035927981531652230) (lf 3473791) (lf 1044926379994841126) (lf 1035927981531652230)) (node (lf 140200551833775) (lf 105557411708956) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 136347495694394) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164312) (lf 9002947931467330224136) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2617319431) (lf 141304224751857) (lf 7674692288364302270476) (lf 2617319431)) (node (lf 105015105904807) (lf 17046683676) (lf 936852081955274800) (lf 105015105904807)) (node (lf 8560262142083443753096) (lf 9297978755151535980574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 1004396186398179364) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113811198697607) (lf 3375413) (lf 6936741465019331723284) (lf 113811198697607)) (node (lf 103915996995733) (lf 138550679928886) (lf 1098992666072973368) (lf 103915996995733)) (node (lf 8781650092566125297862) (lf 918826689403387944) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332567834670) (lf 127557509644336) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 86441664369572064459407374) (lf 3514795) (lf 801730897383931940) (lf 86441664369572064459407374)) (node (lf 4094124061) (lf 1080950779503951900) (lf 4094124061) (lf 4094124061)) (node (lf 2023623) (lf 900818887963639860) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 5239505895649074839560) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 57728185999397) (lf 13423370312) (lf 8781713119864653971494) (lf 57728185999397)) (node (lf 4362543153) (lf 1144019866924613660) (lf 4362543153) (lf 4362543153)) (node (lf 843843) (lf 1144019866924875840) (lf 843843) (lf 843843)) (node (lf 2056315) (lf 6567707499954620760076) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1188989884648439812) (lf 3326211) (lf 8781713105571002810380) (lf 1188989884648439812)) (node (lf 4362477615) (lf 95668786282536) (lf 1062963868517138480) (lf 4362477615)) (node (lf 59928551710733) (lf 9298023791147809767454) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063176) (lf 1062965521542905892) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46731190509573) (lf 3211583) (lf 9002812830075578630164) (lf 46731190509573)) (node (lf 31339772796967) (lf 12885688384) (lf 8560226102284798001212) (lf 31339772796967)) (node (lf 12396716465226540220488) (lf 810743596881182766) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773452463) (lf 140751649783858) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1351717) (lf 3309935) (lf 8560136017098110894116) (lf 1351717)) (node (lf 16913006781) (lf 810743593928343580) (lf 16913006781) (lf 16913006781)) (node (lf 2040025) (lf 1080962874132398132) (lf 2040025) (lf 2040025)) (node (lf 139104933028069) (lf 747672308155727880) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959808043) (lf 109964249595932) (lf 8707664936990316838954) (lf 3959808043)) (node (lf 97926681115943859833552900) (lf 1144027563506122780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1117024657037197408) (lf 7852597349) (lf 7852597349)) (node (lf 114852565098911132447113276) (lf 8707601870102859120652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 8560054939110678544396) (lf 1138823)) (node (lf 3288637453) (lf 109964249792584) (lf 8707746001783609655338) (lf 3288637453)) (node (lf 13893165191) (lf 6641611579735509680158) (lf 13893165191) (lf 13893165191)) (node (lf 7986864231) (lf 950357387305697292) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3277077) (lf 882783596853985294) (lf 13624254603)) (node (lf 133053122248883) (lf 113261375242286) (lf 8707709977384637136946) (lf 133053122248883)) (node (lf 121509793800333) (lf 6715398561528040243240) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 140751649685542) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1499287) (lf 3359055) (lf 747687701318516772) (lf 1499287)) (node (lf 66524279136309) (lf 116562057658446) (lf 8781695128555888640080) (lf 66524279136309)) (node (lf 102762974726248130400632852) (lf 927837187193028654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 1071972722408276028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96218610196615) (lf 3219847) (lf 1153014974235623462) (lf 96218610196615)) (node (lf 34638307647519) (lf 1116991671687872540) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 9298276005921082507318) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130803) (lf 936823494652919816) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630814725) (lf 140204578824383) (lf 801717703244398604) (lf 4630814725)) (node (lf 61026184060967) (lf 12080021532) (lf 1098976173398310960) (lf 61026184060967)) (node (lf 114912455614601) (lf 8855247890182446678046) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500754985) (lf 1062965520066510862) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3227943) (lf 6272631656766815633428) (lf 1171471)) (node (lf 33538930286613) (lf 136351522422836) (lf 855787287454646328) (lf 33538930286613)) (node (lf 100949364644900102929465414) (lf 92365419659304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 1098994318964588586) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3959660571) (lf 3473751) (lf 9002776810074652622884) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 139654083887216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 918833285130829876) (lf 974871) (lf 974871)) (node (lf 1153054011731837136) (lf 1062972121565462608) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 22542605918217) (lf 548892) (lf 8560136018197622521894) (lf 22542605918217)) (node (lf 1144019871287656622) (lf 6442926108) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 794719) (lf 7822320312737077985344) (lf 794719) (lf 794719)) (node (lf 13872496542763149099064) (lf 6051171644292049518604) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617434119) (lf 1157564759124410608) (lf 9002857861673805905932) (lf 2617434119)) (node (lf 131404458746027) (lf 100066161770526) (lf 1098981670956531760) (lf 131404458746027)) (node (lf 5167996939) (lf 918821190502924318) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915945) (lf 950357388916310052) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837190347636870) (lf 3408183) (lf 801722100888240148) (lf 927837190347636870)) (node (lf 134702322573461) (lf 13690830906) (lf 1071986461069115448) (lf 134702322573461)) (node (lf 8781650092016033906830) (lf 954855486422417448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 130856044576816) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 999903581552459926) (lf 3260771) (lf 9002812838871671652388) (lf 999903581552459926)) (node (lf 35738221977629) (lf 783718697226534940) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777753) (lf 7600977391653600460852) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 630578718380752904) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 57727649128457) (lf 786467) (lf 93462246850602) (lf 57727649128457)) (node (lf 140750441922748) (lf 1080973869248479260) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 7600977402648716738632) (lf 1925349) (lf 1925349)) (node (lf 17114833147) (lf 8707529812508821061644) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1188989886728839172) (lf 3211529) (lf 1153055654421626892) (lf 1188989886728839172)) (node (lf 62126769446959) (lf 105564391079976) (lf 1099005860212703280) (lf 62126769446959)) (node (lf 59928551661581) (lf 9298059819944828796958) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 1099000915631702052) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980840616371454885892) (lf 3506497) (lf 1098959680723943444) (lf 83418980840616371454885892)) (node (lf 34638441930775) (lf 139650862661696) (lf 1153049060572987452) (lf 34638441930775)) (node (lf 132505178595529) (lf 7084369475098456277038) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 116011630624824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 125906229469349) (lf 3441009) (lf 1153024869706203172) (lf 125906229469349)) (node (lf 35738356244535) (lf 900815587817930780) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 9150666023434607001652) (lf 1007691) (lf 1007691)) (node (lf 136905641205941) (lf 8560036922513145774088) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11678343306) (lf 138551552344092) (lf 855777391849963562) (lf 11678343306)) (node (lf 125908377215173) (lf 1135023662652096540) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 74772361117704) (lf 7315693605) (lf 7315693605)) (node (lf 141304224768189) (lf 6272640659568023879692) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1597579) (lf 2089087) (lf 1153014972490792972) (lf 1597579)) (node (lf 7315267597) (lf 1144026468625399884) (lf 8781695107665167712298) (lf 7315267597)) (node (lf 57729796874311) (lf 7379481342685233922078) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1004406080392364044) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3490077) (lf 6936777490517815869454) (lf 11476885643)) (node (lf 1482805) (lf 136351119769646) (lf 8707718984583891894322) (lf 1482805)) (node (lf 8117504253868195217548) (lf 8855220874082240544808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 950357389318963242) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282224791) (lf 3178833) (lf 8560036937906308562980) (lf 12282224791)) (node (lf 35737953542185) (lf 139651802185806) (lf 8781713156148537688168) (lf 35737953542185)) (node (lf 134704470204565) (lf 1116988373153349678) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 140751649865788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127004935774343) (lf 3441021) (lf 936839987327270950) (lf 127004935774343)) (node (lf 96114251527134608588390430) (lf 864791188308672540) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8389402717) (lf 1116998268757737530) (lf 8389402717) (lf 8389402717)) (node (lf 17114783987) (lf 8560136001704948105224) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 9445881518900173848766) (lf 1153019370537369612) (lf 13221568645)) (node (lf 25841409253391) (lf 13422362652) (lf 114354578456624) (lf 25841409253391)) (node (lf 119310502109321) (lf 819741997492781086) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 950350790772703252) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961448981879698046982) (lf 3375405) (lf 6936714443421567451156) (lf 9961448981879698046982)) (node (lf 64325255864341) (lf 105565330604086) (lf 1098981670956531768) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 864783493874843688) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399366860) (lf 14160429104) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 86871821664394) (lf 3440987) (lf 846766893926055972) (lf 86871821664394)) (node (lf 1548349) (lf 756691601501437980) (lf 1548349) (lf 1548349)) (node (lf 1777863) (lf 1135006070465839156) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 140753059340392) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727649128487) (lf 13087604776) (lf 1153024869840420902) (lf 57727649128487)) (node (lf 1581121) (lf 139646432919580) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 927847082797678656) (lf 1827023) (lf 1827023)) (node (lf 141303956283625) (lf 6936615359831718608908) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13355786375) (lf 1157563659344281792) (lf 8707745985290935238668) (lf 13355786375)) (node (lf 131403384938639) (lf 112160789856286) (lf 1071961172301299760) (lf 131403384938639)) (node (lf 13758980235) (lf 1080950779504181278) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 950362886474530852) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812127763) (lf 3211577) (lf 1044916484390125588) (lf 1812127763)) (node (lf 134702322458773) (lf 16107044922) (lf 7231979464182001549372) (lf 134702322458773)) (node (lf 62127843434573) (lf 9298239969427482083368) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 116010422566962) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4362330141) (lf 3211625) (lf 936838887815708708) (lf 4362330141)) (node (lf 68723839311901) (lf 864783491727163420) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510288969) (lf 9298077846437966217268) (lf 6510288969) (lf 6510288969)) (node (lf 112434528969722038816768052) (lf 639585917098639368) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 128104447402121) (lf 16644595832) (lf 936842186350526506) (lf 128104447402121)) (node (lf 614467) (lf 112156629106716) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8855365009061525962828) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 6272631652368769122316) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11342520453) (lf 3326217) (lf 747675606690611214) (lf 11342520453)) (node (lf 62126769446953) (lf 116559507521576) (lf 140753326932016) (lf 62126769446953)) (node (lf 114912724082885) (lf 9371864810638310735902) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 91265035534374) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283283) (lf 3227973) (lf 9002857866071852417044) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 13422559304) (lf 9003083068043453907004) (lf 93696104730989123407855654)) (node (lf 131955422773452) (lf 864786790262194222) (lf 131955422773452) (lf 131955422773452)) (node (lf 1974385) (lf 129757338239032) (lf 1974385) (lf 1974385))) (node (node (lf 125356406538405) (lf 3178869) (lf 9002947946860493013028) (lf 125356406538405)) (node (lf 35738356211759) (lf 1080959575597105180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 1135007169977466934) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 8560054936911655288840) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 128654538793098) (lf 918841536971112478) (lf 7010609518202224869418) (lf 128654538793098)) (node (lf 8412670172896167502018) (lf 139646433230876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1004417075240370184) (lf 16443580645) (lf 16443580645)) (node (lf 141304224719085) (lf 7231871351402665394188) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 765688905688498188) (lf 155653)) (node (lf 4093992997) (lf 107214464090164) (lf 8781496949281563050026) (lf 4093992997)) (node (lf 1630279) (lf 1144050653250650140) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 950349690724188172) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3162383) (lf 765690005200125966) (lf 1138699)) (node (lf 63225878470707) (lf 139649252048936) (lf 855781789896474674) (lf 63225878470707)) (node (lf 121510062301381) (lf 1080950779504492574) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 122606687027238) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087049461892) (lf 3457353) (lf 9003056024455457079316) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 113263388508236) (lf 9003074061943710777406) (lf 855784546461073558)) (node (lf 1728707) (lf 864786792409727022) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 950367286131720252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30239724216359) (lf 3375481) (lf 1153052357497307172) (lf 30239724216359)) (node (lf 69823350956063) (lf 98959939239964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 9371810780636921724982) (lf 1826971) (lf 1826971)) (node (lf 9150688575524852891828) (lf 936823494652854280) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1409359877) (lf 115457101795695841518534718) (lf 882782497342357516) (lf 1409359877)) (node (lf 11068532865974057385996) (lf 136352529055840) (lf 1153055656434892842) (lf 11068532865974057385996)) (node (lf 57729796874249) (lf 9297942726354516951070) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 950349690858405902) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 3178789) (lf 8781496933888400261134) (lf 9887797112474035109892)) (node (lf 33538661834789) (lf 105565196386356) (lf 8707908135768241799218) (lf 33538661834789)) (node (lf 1695823) (lf 9150395800859894513704) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 950367284923760682) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118757323341960) (lf 3375445) (lf 765702100364902436) (lf 118757323341960)) (node (lf 94300641436780481776877608) (lf 139652204838996) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9003002017000365523092) (lf 9372080992216517935150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 1098994320306765886) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1035927981531660455) (lf 3383707) (lf 6936777503711955402790) (lf 1035927981531660455)) (node (lf 140200686117039) (lf 1116992771199516700) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369933) (lf 113256140750906) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363702) (lf 8560226073697495678984) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221666949) (lf 141304358969585) (lf 140746884055052) (lf 13221666949)) (node (lf 61026049777679) (lf 16107044892) (lf 17180327984) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 819742000042917918) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 1062965520469164052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198697611) (lf 3162419) (lf 765693303735009300) (lf 113811198697611)) (node (lf 93091568025198314593337364) (lf 12214599734) (lf 140750642249784) (lf 93091568025198314593337364)) (node (lf 113813078204559) (lf 9298059825442386935848) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 116011630624816) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127663780156267462668) (lf 3440993) (lf 1071946878650023972) (lf 85837127663780156267462668)) (node (lf 4094124085) (lf 864777994168942620) (lf 4094124085) (lf 4094124085)) (node (lf 1728663) (lf 7527172400960118521908) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 140753462091886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26940786647049) (lf 12885426211) (lf 8707800042780114944038) (lf 26940786647049)) (node (lf 35738222010417) (lf 1080969471201902620) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 1080969471202164800) (lf 843877) (lf 843877)) (node (lf 1121531563521933528) (lf 6124985642184786214924) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 1153035863212032012) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 136350046027806) (lf 1071964470836232240) (lf 1071961176664260750)) (node (lf 1679437) (lf 864777996316704798) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 950373881590972452) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 801722101290909716) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 112163071557696) (lf 1153025970828460092) (lf 1098981675319459988)) (node (lf 62127843418185) (lf 7379508373079091216430) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485263) (lf 1062972119552196658) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 319523) (lf 3211631) (lf 7010609514903689986084) (lf 319523)) (node (lf 139101174472885) (lf 1116985074618007580) (lf 139101174472885) (lf 139101174472885)) (node (lf 1777877) (lf 9150539922645040398388) (lf 1777877) (lf 1777877)) (node (lf 139104664576213) (lf 7674584199774221926408) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127554691580040) (lf 107214597963804) (lf 140748897255466) (lf 127554691580040)) (node (lf 46734412161093) (lf 113256140750876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016514) (lf 1135023662652194900) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 14020088513050675347516) (lf 7010501415318493364236) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 139104127525053) (lf 7010528436916257636364) (lf 1138821)) (node (lf 7315365931) (lf 13087014970) (lf 8707718980185845383210) (lf 7315365931)) (node (lf 15503794375) (lf 756691605259616286) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1004396184787566604) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3326223) (lf 1153014972625010702) (lf 9597722763)) (node (lf 133602945179827) (lf 105564793733166) (lf 140749434191922) (lf 133602945179827)) (node (lf 121510062301325) (lf 9298239963929923944478) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 1044957720237375526) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237139) (lf 3342667) (lf 1153051256911921172) (lf 1237139)) (node (lf 1107989974220062870) (lf 136353133035596) (lf 1153049061109858372) (lf 1107989974220062870)) (node (lf 64327135043605) (lf 9150485876150976970798) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 1044957721713770556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811084653856798556166) (lf 3506553) (lf 6936741474914936373286) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 954862082686615580) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 1116992771199860790) (lf 2056395) (lf 2056395)) (node (lf 8523817079) (lf 140746615554056) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483134469) (lf 141304358953151) (lf 1071933684510490636) (lf 2483134469)) (node (lf 61026184060971) (lf 10603446300) (lf 1044932977064558640) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 7379508364282998194206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 950362884998135822) (lf 1908841) (lf 1908841))) (node (node (lf 13691363466) (lf 3326245) (lf 8707800029585975410702) (lf 13691363466)) (node (lf 64324987412517) (lf 116560312827956) (lf 9003074055346641010738) (lf 64324987412517)) (node (lf 61028331806735) (lf 9150404808059149271080) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 1062965521945559082) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14496727176) (lf 3539285) (lf 8560054952304818077732) (lf 14496727176)) (node (lf 34638576115755) (lf 17046683744) (lf 34638576115755) (lf 34638576115755)) (node (lf 729111) (lf 9371765743541136310324) (lf 729111) (lf 729111)) (node (lf 141303419314385) (lf 1044951125986181200) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1384489) (lf 3506559) (lf 1062940778772758566) (lf 1384489)) (node (lf 140200551833759) (lf 109955995090972) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 138546787385402) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164280) (lf 1153035862943596552) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1543626759) (lf 141304224751809) (lf 8560136003903971360780) (lf 1543626759)) (node (lf 96218744414351) (lf 92369580261406) (lf 1044938474622779440) (lf 96218744414351)) (node (lf 1663051) (lf 9371765731446508404766) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 90165523906596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198828687) (lf 3424565) (lf 8707628896098669903892) (lf 113811198828687)) (node (lf 134702859460787) (lf 139650191573046) (lf 1062977062656868408) (lf 134702859460787)) (node (lf 8191291231262545068174) (lf 7822347321140702724136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110620845065368920025317422) (lf 127558314950704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 105014032031895) (lf 3539297) (lf 6936777502612443775012) (lf 105014032031895)) (node (lf 8389107771) (lf 1116979577059786780) (lf 8389107771) (lf 8389107771)) (node (lf 1630359) (lf 8855337974269622157364) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 6124949611188743929864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57727112224777) (lf 13691805772) (lf 1153051258119880742) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 918844280247222300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 9150666030031676768320) (lf 843811) (lf 843811)) (node (lf 8523849851) (lf 666609714423037964) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 9003074034455920082956) (lf 9740205152082650513412)) (node (lf 7583703087) (lf 98967321215016) (lf 1071971067906097200) (lf 7583703087)) (node (lf 59928820162629) (lf 7527172388865490616350) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 1062972118612672548) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801187861) (lf 3350935) (lf 1153019371074240532) (lf 46732801187861)) (node (lf 31339772796951) (lf 131954281152576) (lf 8707800054874742849596) (lf 31339772796951)) (node (lf 12396716473473078771788) (lf 9150395804158429397038) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140203773255855) (lf 116011093688376) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3557105701) (lf 3342703) (lf 8707709969688055742500) (lf 3557105701)) (node (lf 16912982196) (lf 819750793317302300) (lf 16912982196) (lf 16912982196)) (node (lf 761931) (lf 1116991671688233012) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 747672308692598792) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959775243) (lf 116561319460892) (lf 9002812842170206535722) (lf 3959775243)) (node (lf 117111747322053) (lf 116554675683356) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9298276037806919712880) (lf 7047258181) (lf 7047258181)) (node (lf 14020088509751603462204) (lf 8781388846397831544844) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 8707628891700623392780) (lf 1204359)) (node (lf 7315267621) (lf 1080976073842098252) (lf 1153029268155433002) (lf 7315267621)) (node (lf 15503777927) (lf 6715398556030482104350) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 116007872430092) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403045515) (lf 3293461) (lf 936826793187737614) (lf 10403045515)) (node (lf 1089971177462849682) (lf 116559910174766) (lf 8781496953679609561138) (lf 1089971177462849682)) (node (lf 130305886822541) (lf 783718698031890472) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 93464058789930) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3440975) (lf 747687701855387684) (lf 10671546515)) (node (lf 35737953558569) (lf 13825212494) (lf 9003056057440805912656) (lf 35737953558569)) (node (lf 134704738771141) (lf 954858784957300782) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510795824) (lf 1071979319478042684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 127005338443943) (lf 3375485) (lf 91263223595046) (lf 127005338443943)) (node (lf 69823216672815) (lf 1135006070465789980) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 900825483422728250) (lf 1810525) (lf 1810525)) (node (lf 17114800375) (lf 1044909887320424456) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 9463472261) (lf 9445881521099734106334) (lf 6936777489418304241676) (lf 9463472261)) (node (lf 34637904994319) (lf 12214255644) (lf 140749434142768) (lf 34637904994319)) (node (lf 128106595147913) (lf 9150395795362336374814) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738633) (lf 1062972117136277518) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 25840603750411) (lf 3260711) (lf 738671705970737172) (lf 25840603750411)) (node (lf 64325524332597) (lf 138550545711156) (lf 936852081955274808) (lf 64325524332597)) (node (lf 100948774286038799349235726) (lf 1144006672785031208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 140751649718314) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3959676955) (lf 3490135) (lf 1153014974101405732) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 954862082686664756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153054011731804368) (lf 1071972723750453328) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 57727112241189) (lf 1597468) (lf 8707709970787567370278) (lf 57727112241189)) (node (lf 1144019871287656606) (lf 131948912001052) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 900825485033406528) (lf 778319) (lf 778319)) (node (lf 141303956300021) (lf 6124958620587021942796) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 4765048839) (lf 1157564759124410560) (lf 1153024868095590412) (lf 4765048839)) (node (lf 131403384971407) (lf 10603675678) (lf 140750105313328) (lf 131403384971407)) (node (lf 99740291179273090748661770) (lf 927828389891883038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 1004400584444756004) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837191354310794) (lf 3424567) (lf 81367618945044) (lf 927837191354310794)) (node (lf 103915996881045) (lf 13825065018) (lf 1099008059235991608) (lf 103915996881045)) (node (lf 1712209) (lf 8855392010868080934952) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 130856849883184) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 999903581552459918) (lf 3309923) (lf 1153019372147982372) (lf 999903581552459918)) (node (lf 68723839311925) (lf 810740295393411100) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510288981) (lf 7822338320538517733428) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 7674476113383164837896) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 57728185999369) (lf 786499) (lf 846770192460939306) (lf 57728185999369)) (node (lf 17181450430) (lf 1117002666804314140) (lf 17181450430) (lf 17181450430)) (node (lf 1990885) (lf 8855355999663247949896) (lf 1990885) (lf 1990885)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11342520455) (lf 3227913) (lf 738668407435853838) (lf 11342520455)) (node (lf 4362477609) (lf 109962437656616) (lf 140753058463792) (lf 4362477609)) (node (lf 100344827939109294114947140) (lf 9371846796239801221150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 140751649669156) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981059645553156100) (lf 3522881) (lf 140747420925972) (lf 10182981059645553156100)) (node (lf 65424767508519) (lf 112163608428616) (lf 8781713131959281877052) (lf 65424767508519)) (node (lf 132505178579145) (lf 819750796135940142) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762365821102) (lf 127557509644344) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 125905424130181) (lf 3457393) (lf 8707718976887310499876) (lf 125905424130181)) (node (lf 35738356244527) (lf 927837185984806940) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 9298239976024551850036) (lf 1007643) (lf 1007643)) (node (lf 136905641074869) (lf 8707610875103090622472) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15704899755) (lf 139651063988252) (lf 1062942977796014122) (lf 15704899755)) (node (lf 125908377247941) (lf 131948912312348) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 116007603994632) (lf 7852564549) (lf 7852564549)) (node (lf 139105067245805) (lf 747674507178983436) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 801717702841729036) (lf 1597587)) (node (lf 4093943821) (lf 113262784675918) (lf 1153049059365027882) (lf 4093943821)) (node (lf 57729796874309) (lf 7527055295275178770462) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 950367282910494732) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3522845) (lf 8781451897892126474254) (lf 13624500363)) (node (lf 33538930286643) (lf 138550143057966) (lf 8781505960878864318514) (lf 33538930286643)) (node (lf 8707800064226900869260) (lf 9371729708147047514152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 116009885696042) (lf 7584194637) (lf 7584194637))) (node (node (lf 12282159239) (lf 3211601) (lf 8707610890496253411364) (lf 12282159239)) (node (lf 66524816023605) (lf 14227865684) (lf 1153055660864077932) (lf 66524816023605)) (node (lf 9003002018649834406084) (lf 1135002771931267118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 140750105600060) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100617059360903) (lf 3473789) (lf 1044926379994775590) (lf 100617059360903)) (node (lf 106115691372719) (lf 900819985864507420) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321693) (lf 1135012667535654970) (lf 6510321693) (lf 6510321693)) (node (lf 16577880247) (lf 8707709954294892953608) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 9408965512754617893054) (lf 846753699786588172) (lf 10000375941)) (node (lf 61026049810471) (lf 13690830876) (lf 127550328602672) (lf 61026049810471)) (node (lf 128106595131529) (lf 7084369466302363254814) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 950352989795991572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105863866925062) (lf 3506477) (lf 8707601874500905631764) (lf 9961593105863866925062)) (node (lf 33538661720085) (lf 109963377180726) (lf 140750105313336) (lf 33538661720085)) (node (lf 131405666967751) (lf 8855301938875533361192) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 14965735472) (lf 1957999) (lf 1957999))) (node (node (lf 1946329101) (lf 3490139) (lf 855774093315014692) (lf 1946329101)) (node (lf 35738222026805) (lf 783713199668314140) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023641) (lf 7822284277342989189172) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 140753059438696) (lf 16846332147) (lf 16846332147))) (node (node (lf 31338833174537) (lf 13087653934) (lf 8781505954281794551846) (lf 31338833174537)) (node (lf 4362592317) (lf 900825483422728220) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 8855365002464456196160) (lf 2089183) (lf 2089183)) (node (lf 141303956283609) (lf 7231763265011608305676) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 8781532961585907662860) (lf 11208351879)) (node (lf 131404458745999) (lf 113260301500446) (lf 1098982770468175920) (lf 131404458745999)) (node (lf 15772278987) (lf 1116979577060016158) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 1004406082002976804) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 3277113) (lf 1062930883168043028) (lf 10403094675)) (node (lf 846776247694688404) (lf 16643981370) (lf 7674701321951836094524) (lf 846776247694688404)) (node (lf 53331750412361) (lf 9372026945722454507560) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058031) (lf 122607492333618) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6509813789) (lf 3309929) (lf 1044925280483213348) (lf 6509813789)) (node (lf 4094074909) (lf 900812289282998300) (lf 4094074909) (lf 4094074909)) (node (lf 8120967257) (lf 9371864822732938641460) (lf 8120967257) (lf 8120967257)) (node (lf 112434676543674628493180980) (lf 8707502788712033533960) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 128104447385737) (lf 16913031292) (lf 1044928579018031146) (lf 128104447385737)) (node (lf 1614019) (lf 1080976068271767580) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1117004865827766348) (lf 1892547) (lf 1892547)) (node (lf 1144052860663513322) (lf 738667307924226060) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 13490004101) (lf 3178765) (lf 6936723447322287325198) (lf 13490004101)) (node (lf 11216124835161333678120) (lf 11275075624) (lf 1099009158747635760) (lf 11216124835161333678120)) (node (lf 130306155323595) (lf 9298086841542593069086) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 116009617195046) (lf 7449960491) (lf 7449960491))) (node (node (lf 12147925125) (lf 3260741) (lf 8560226080294565445652) (lf 12147925125)) (node (lf 93696104730989123407855638) (lf 131954818023496) (lf 1153052359107919932) (lf 93696104730989123407855638)) (node (lf 131955422773448) (lf 95663954542638) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946281) (lf 134154579509304) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 125355601207428) (lf 3195253) (lf 1153035864822644772) (lf 125355601207428)) (node (lf 35738356211743) (lf 1116988373152940060) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 1144014369366425654) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 8707628889501600137224) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3288686629) (lf 107212987695134) (lf 7231970447087142141994) (lf 3288686629)) (node (lf 7822338331541218279556) (lf 1117024657037197340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1044951121154342920) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719069) (lf 7674593209172499939340) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 155655) (lf 139104664527069) (lf 6567806579146423091212) (lf 155655)) (node (lf 2885984269) (lf 878307492667850806) (lf 9002857878166480322602) (lf 2885984269)) (node (lf 5302198343) (lf 1144052852273938460) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1004392886252634124) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3211535) (lf 6936741461720796839950) (lf 1006739467)) (node (lf 92487031319406406334308386) (lf 98967723868206) (lf 936846584397103154) (lf 92487031319406406334308386)) (node (lf 130306155323589) (lf 1116979577060327454) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 950362886608748582) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3162443) (lf 1153049057888632852) (lf 1237015)) (node (lf 1107989974220161190) (lf 116561923440716) (lf 8560226106682844512324) (lf 1107989974220161190)) (node (lf 1990867) (lf 8855301942174068244526) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 950373883201585212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30239321546759) (lf 3408249) (lf 1153055656032239652) (lf 30239321546759)) (node (lf 34638576148527) (lf 864790088797028380) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 918834385984782390) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 1044909887320358920) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483101701) (lf 141304358985975) (lf 936825693676109836) (lf 2483101701)) (node (lf 1433647) (lf 138551552344160) (lf 97860293378096) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 6715425577628246376478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 950352989393338382) (lf 16577781927) (lf 16577781927))) (node (node (lf 9463480452) (lf 3195173) (lf 9002857862773317533710) (lf 9463480452)) (node (lf 33538661834773) (lf 109963242962996) (lf 8781695112063214223410) (lf 33538661834773)) (node (lf 44535523139655) (lf 819747495050919976) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639757) (lf 950373881993625642) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14496743572) (lf 3391829) (lf 6936741473815424745508) (lf 14496743572)) (node (lf 11511308765289750364200) (lf 16107044960) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 729171) (lf 819754092120686644) (lf 729171) (lf 729171)) (node (lf 141303419347177) (lf 140751649882174) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1035923583082487942) (lf 3408255) (lf 846767993437749286) (lf 1035923583082487942)) (node (lf 140200686117023) (lf 1135007169977434140) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 1080977167783411770) (lf 6241755165) (lf 6241755165)) (node (lf 2039929) (lf 8707800026287440527368) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 141304358969537) (lf 7010609501709550452748) (lf 13221798021)) (node (lf 91277957943850287122169894) (lf 16643981340) (lf 855787287454646320) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 8855256897381701435422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 950350791846445092) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96217938911367) (lf 3195187) (lf 6567806583544469602324) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 131953610063926) (lf 1044949469739221048) (lf 93091568025196665124454420)) (node (lf 131405532717199) (lf 7600977385056530694184) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 116012436029488) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302559) (lf 3473761) (lf 1098968476816900132) (lf 1302559)) (node (lf 33539064504349) (lf 900806791724777500) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023647) (lf 7600959377255090946100) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 140753864646772) (lf 2007157) (lf 2007157))) (node (node (lf 57727649128485) (lf 12885450816) (lf 8707908129171172032550) (lf 57727649128485)) (node (lf 4362575929) (lf 1116998268757737500) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 1116998268757999680) (lf 876647) (lf 876647)) (node (lf 1153058410315186392) (lf 6272559594774731063308) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1122313) (lf 3293443) (lf 8707908114877520871436) (lf 1122313)) (node (lf 1071961176664227982) (lf 138549069316126) (lf 140750642249776) (lf 1071961176664227982)) (node (lf 44535388921925) (lf 8855301933377975222302) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789159081) (lf 1044951123033391140) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 3506491) (lf 6936777493816350752788) (lf 1220629)) (node (lf 1499191) (lf 113262583201856) (lf 8707746011679214305340) (lf 1499191)) (node (lf 62128917192781) (lf 7527082325669036064814) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 1098994319501459506) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352291) (lf 3244399) (lf 7231970443788607258660) (lf 352291)) (node (lf 12886450356) (lf 1134999473395925020) (lf 12886450356) (lf 12886450356)) (node (lf 16711885001) (lf 9298113875234985246772) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576181) (lf 8560027915313891016712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127554691563656) (lf 13086703644) (lf 801734195918815274) (lf 127554691563656)) (node (lf 97926681079912863791333380) (lf 1080977167783411740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 9150666041026793046100) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675216444) (lf 7674584201973245181964) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131228) (lf 7231889365801174908940) (lf 1204357)) (node (lf 7315218445) (lf 1116999922857476160) (lf 8781505956480817807402) (lf 7315218445)) (node (lf 13490512007) (lf 8855193846986918133790) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 116007872364556) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3195157) (lf 78069084061710) (lf 10403029131)) (node (lf 133602945163411) (lf 109962840309806) (lf 7010609522600271380530) (lf 133602945163411)) (node (lf 130306155323533) (lf 9372026940224896368670) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 1062965521677123622) (lf 16846250155) (lf 16846250155))) (node (node (lf 1302679) (lf 3375437) (lf 1153055654958497812) (lf 1302679)) (node (lf 35737953558581) (lf 138552156323916) (lf 8781713136357328388164) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 918829987938271278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 1062965523153518652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88859811120682653817520134) (lf 3539321) (lf 7010528451209908797478) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 98962489376796) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 1135007169977778230) (lf 1663131) (lf 1663131)) (node (lf 8121147447) (lf 7674647250169005228040) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630618117) (lf 141304358887615) (lf 1098955282677366796) (lf 4630618117)) (node (lf 34637904994343) (lf 11274616860) (lf 1062947375842476080) (lf 34637904994343)) (node (lf 114912455614661) (lf 7600869293167915466782) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243913) (lf 950363984509779982) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112159649513604) (lf 3162407) (lf 8781713106670514438158) (lf 112159649513604)) (node (lf 64324987412501) (lf 12080382004) (lf 1153051258925187122) (lf 64324987412501)) (node (lf 43435743043599) (lf 9371765736944066543656) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590605) (lf 1071972721200316458) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 3359063) (lf 8707628904894762926116) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 136355548954736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 680007) (lf 864790088797077556) (lf 680007) (lf 680007)) (node (lf 1153054011731837160) (lf 1044957723055947856) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 26940786663461) (lf 3539327) (lf 140748628885542) (lf 26940786663461)) (node (lf 140200551768223) (lf 112155286781980) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 139646433230906) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 8781713103371979554824) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2617368583) (lf 141304224686273) (lf 8707709956493916209164) (lf 2617368583)) (node (lf 131403384971431) (lf 95668115193886) (lf 1062952873400696880) (lf 131403384971431)) (node (lf 5302231115) (lf 864777994169171998) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 116009482977316) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206178758790) (lf 3506485) (lf 9002776801278559600660) (lf 783713206178758790)) (node (lf 99517816152213) (lf 12885426234) (lf 1071984262045827128) (lf 99517816152213)) (node (lf 8781650092566125297806) (lf 8855364989270316662824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110621361578709332567638062) (lf 129756532932656) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 105014032031887) (lf 3162467) (lf 7674647265562168016932) (lf 105014032031887)) (node (lf 68723570860061) (lf 1134993975837704220) (lf 68723570860061) (lf 68723570860061)) (node (lf 2023575) (lf 9298059832039456702516) (lf 2023575) (lf 2023575)) (node (lf 68727597867061) (lf 6272523563778688778248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31339370061833) (lf 13826023502) (lf 1153052357631524902) (lf 31339370061833)) (node (lf 141300197744829) (lf 927851479636181020) (lf 141300197744829) (lf 141300197744829)) (node (lf 106994141370981130044981282) (lf 9372026958916594040896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615675) (lf 6936642381429482881036) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 1153051256375050252) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 100066832859176) (lf 1062977062656868400) (lf 35737416622121)) (node (lf 44535388872717) (lf 7822320294045380313118) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1071972720797663268) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182836931262867980292) (lf 3375425) (lf 846758097833099284) (lf 10182836931262867980292)) (node (lf 65424767508531) (lf 136352327729216) (lf 1153035866433257532) (lf 65424767508531)) (node (lf 114912858317001) (lf 9297969756748374245422) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017742) (lf 116011227922488) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88255274414891845003001860) (lf 3375473) (lf 8781496945983028166692) (lf 88255274414891845003001860)) (node (lf 138551351550132) (lf 95661404307484) (lf 138551351550132) (lf 138551351550132)) (node (lf 1007709) (lf 1135006070466150452) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 6936723444023752441864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7181131819) (lf 13087014940) (lf 1153019372550635562) (lf 7181131819)) (node (lf 125907840344261) (lf 1080980466318344220) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 950349690455752712) (lf 7047258149) (lf 7047258149)) (node (lf 141304224768245) (lf 9002749775282748817420) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1597575) (lf 9335178535360133824700) (lf 8781415867995595816972) (lf 1597575)) (node (lf 4094042125) (lf 1117004870861127756) (lf 8707800044979138199594) (lf 4094042125)) (node (lf 8486430125394151096454) (lf 783713200473751582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 122604942196748) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3375389) (lf 1062927584633159694) (lf 11476787339)) (node (lf 133052988022930) (lf 11677728814) (lf 9002857882564526833714) (lf 133052988022930)) (node (lf 130306960629901) (lf 7600842277067709333544) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501035) (lf 116009885630506) (lf 8389501035) (lf 8389501035))) (node (node (lf 12282159251) (lf 3457359) (lf 6936723459416915230756) (lf 12282159251)) (node (lf 66524816023607) (lf 136353267253326) (lf 8781713142954398154832) (lf 66524816023607)) (node (lf 134704738771093) (lf 9150539919346505515054) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488242360368) (lf 1098994320172548156) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 100616656707719) (lf 3391869) (lf 846767993437683750) (lf 100616656707719)) (node (lf 69823216672799) (lf 1144013269854748700) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 105559559241786) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 140746615619592) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 9445881521099733975230) (lf 8707664920497642422284) (lf 10000343173)) (node (lf 61026184060943) (lf 475164) (lf 103358120001584) (lf 61026184060943)) (node (lf 128107132035269) (lf 9297969747952281223198) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738601) (lf 140751649488910) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 25840603750407) (lf 3309863) (lf 6567779561946705330196) (lf 25840603750407)) (node (lf 31339638464533) (lf 139650057355316) (lf 1044938474622779448) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 7379562412976084877352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416012) (lf 116010422517808) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10671579283) (lf 3359067) (lf 801730896981262372) (lf 10671579283)) (node (lf 94905178115550791936065562) (lf 139654620758136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777875) (lf 98962489425972) (lf 1777875) (lf 1777875)) (node (lf 1153054011597586640) (lf 1071979320820219984) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31339370061863) (lf 10603749406) (lf 8781496947082539794470) (lf 31339370061863)) (node (lf 1144019871287591070) (lf 136347495383068) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1040479) (lf 8855337980866691924032) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 6272532573176966791180) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9597689991) (lf 1157564759124345024) (lf 8707718963693170966540) (lf 9597689991)) (node (lf 105015105872015) (lf 105563719991326) (lf 1044939574134423600) (lf 105015105872015)) (node (lf 13893214411) (lf 954849988058759198) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 116009483042852) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927837191354310790) (lf 3506487) (lf 846758097833033748) (lf 927837191354310790)) (node (lf 134702859460773) (lf 14227767354) (lf 140753326932024) (lf 134702859460773)) (node (lf 44535523156041) (lf 9150539916047970631720) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 134154579509296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 999903581552427150) (lf 3342691) (lf 846766893926121508) (lf 999903581552427150)) (node (lf 4362575901) (lf 819747494782369820) (lf 4362575901) (lf 4362575901)) (node (lf 5973385289) (lf 918833286473154612) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 8707493781512778776584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 92919941079177) (lf 1597536) (lf 855777391849898026) (lf 92919941079177)) (node (lf 17181450428) (lf 1135017065582231580) (lf 17181450428) (lf 17181450428)) (node (lf 1876163) (lf 8855365006862502707272) (lf 1876163) (lf 1876163)) (node (lf 16980599019) (lf 1153002877862707212) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13490004103) (lf 3260681) (lf 6936714440123032567822) (lf 13490004103)) (node (lf 7583703081) (lf 112161460944936) (lf 1071986461069115440) (lf 7583703081)) (node (lf 100344237589254090412032012) (lf 8855355976573503766558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 140752454975524) (lf 1925227) (lf 1925227))) (node (node (lf 12147925139) (lf 3547567) (lf 7010609506107596963860) (lf 12147925139)) (node (lf 34638307680295) (lf 113263120072776) (lf 9003074060844199149628) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 9150404811357684154414) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762097385646) (lf 127558314950712) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 125906229436549) (lf 3482023) (lf 1153025969217847332) (lf 125906229436549)) (node (lf 35738356244511) (lf 954858784151683100) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 864791188308705334) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 765686706665242632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 128654538793098) (lf 878301993499017246) (lf 1098971775351849002) (lf 128654538793098)) (node (lf 117111747289221) (lf 136347495694364) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 950362884595482632) (lf 6778560549) (lf 6778560549)) (node (lf 139105067245757) (lf 747674507715854348) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 873778601320824964) (lf 14093884496544902398014) (lf 76969572433932) (lf 873778601320824964)) (node (lf 7315365925) (lf 116561319559252) (lf 8781713122063677227050) (lf 7315365925)) (node (lf 44535120437257) (lf 783713203023888414) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1044951121422778380) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 1071934784022183950) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 139649654702126) (lf 9002866889763781591090) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 7379508369780556333096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 950362886877184042) (lf 8389501005) (lf 8389501005))) (node (node (lf 10134659209) (lf 3244369) (lf 1153012775078117412) (lf 10134659209)) (node (lf 66524279119913) (lf 131955623329876) (lf 66524279119913) (lf 66524279119913)) (node (lf 8117540287063797563540) (lf 1144009971320225838) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 1044951124778221630) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 127005875364007) (lf 3506557) (lf 1062940778772693030) (lf 127005875364007)) (node (lf 106115691372703) (lf 918834384642424860) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 927851479636181050) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 1153024867827154952) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 141304359002361) (lf 855760899175546892) (lf 11074117765)) (node (lf 34637770743823) (lf 13825064988) (lf 129749620293680) (lf 34637770743823)) (node (lf 128107132035209) (lf 7379517371482252951582) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 116008409235476) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9961593105864873598986) (lf 3457327) (lf 9002749779680795328532) (lf 9961593105864873598986)) (node (lf 64325524299813) (lf 112162400469046) (lf 1062953972912341048) (lf 64325524299813)) (node (lf 114912858267791) (lf 9298023796645367906344) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574827) (lf 116011093688368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 4093878293) (lf 3318163) (lf 936838887815643172) (lf 4093878293)) (node (lf 4362575931) (lf 810734797835190300) (lf 4362575931) (lf 4362575931)) (node (lf 1777815) (lf 864790090944610356) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 1071986467847127148) (lf 16443662515) (lf 16443662515))) (node (node (lf 57728185999399) (lf 13087703092) (lf 9002866883166711824422) (lf 57728185999399)) (node (lf 35738356228145) (lf 918839882200645660) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 954868680561950784) (lf 1826975) (lf 1826975)) (node (lf 9445854497302812360920) (lf 8707502790911056789516) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 8560226075896518934540) (lf 13355835527)) (node (lf 855780147877691534) (lf 116558836432926) (lf 936856480001851440) (lf 855780147877691534)) (node (lf 13893197963) (lf 1134993975837933598) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 950363985986175012) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 3326265) (lf 1071938082557001748) (lf 12013707411)) (node (lf 1098981675319574692) (lf 16912449594) (lf 8560145037491505184828) (lf 1098981675319574692)) (node (lf 62127843434569) (lf 9298275998224501112872) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 950362887414054962) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6510092319) (lf 3342697) (lf 1062939679261130788) (lf 6510092319)) (node (lf 8389107765) (lf 954855485616750620) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 7822347327737772490804) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 7674512142180183867400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 92919873962120) (lf 17047249022) (lf 1062942977795948586) (lf 92919873962120)) (node (lf 1630403) (lf 1117004865827602460) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1144027563506270286) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 6567779557548658819084) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261111941) (lf 3195149) (lf 8707610878401625505806) (lf 110512261111941)) (node (lf 1466419) (lf 131952670539816) (lf 140753461166128) (lf 1466419)) (node (lf 114912724082829) (lf 954849988864278558) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 122606686961702) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295408773) (lf 3293509) (lf 8707800032884510294036) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 136352864600136) (lf 1153055657642852412) (lf 93696104730989123407757334)) (node (lf 131955422757064) (lf 1116988373153038382) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 134155384815672) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1026919682362613892) (lf 3309941) (lf 8781713118765142343716) (lf 1026919682362613892)) (node (lf 69823350956087) (lf 1135002771930857500) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 7822284278442500816950) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 1153014972222357512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 4094042155) (lf 1080971123556745246) (lf 7674692304856976687146) (lf 4094042155)) (node (lf 8412634141899923931268) (lf 1135039055815114780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1044957718224109576) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719037) (lf 8707610877302113878028) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p38329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a649487e71316266aa03c281058950161408332a80715ac9fc5401931624a29ffc5b70f9a4fac40f93fd932e4fee4cc89a6a7f3043c09353f78c3620d29a7d34f132d4fd63ca85bd0c9617943ed86d310694fce0898126a7e3140c3b8868b0bc94fbe3af876b0bc9228e4a588a29133266444c498d9292252c4c648ef934a23ba9f6c1130f420c229f5c7cd0fcd4fa63ba93e78ac61f0a9f2c13902a54f8e2d583ed0a3d4f8612786f6a7bf01b4457c8af132221c2314c6290c4e15429eec68d0de14f6e3d08836a7b3177c0718296a7af17649eac059034d4f4e01e80aea7a300f499280a6a79f181c28d8788a79b17e43364f858bf21ad26fccdf91f094f0e31093c2a797202430086b8a793189437840b18136164a056c0ad001a02c29e3c56b02514f16312868d094606aa9e1c05d03554f062b587950f894efe303878085a7037c1699376a77b1e649ddc5670cd21f1247fc93f11fd4ee624184970b254ed62068448a75f20241b75397881e007a9c6c5d90bbe06ac00a82989ecb004c00c81ab0bb60a626fcc0f11eca084c0fe82151bf14dd62b08550a6df17ec3375333808a146c0824fad8e3619ba4c0c73f052521b612c81aa8f9321b44c047c18f8214f43e44fab8d021aca7d4c62500ba4cca43fc99310fd3e9e2ef82969f4b16bc4094fa18bbe1bc27ccc68d03e93e4e126805d03ee3e3e2ec81aa9ef31a1c4324f5f8c361c849d7428782ca0bac143485d90ba00227aac6050d6503c67c280f10c0a3e9c1018f790ba6086c7aa8dfb812207e2078cf8501e23e6410b81ff043237e67aa8f791f4e224604888948d771c1432040f19f0a217c7af80f1004200ac0188f551f421aec7d3820301e63de235dc4950d7503c67c280f11f4e086c1018f551ef21d6e01f80f38122029a078c85f1ebe4dd40798f55007e060416b82c91f563e3c9c686bb08ca12547d080f111211aee42f8f5f007e060416b8fab271a37e46fd80af0d7620343fc93248d770b5c7d582c91f1e1ce47c99397035a4dd47c286bb0d721a047d48fad1f4a07942f587a90eb64dbc9cfc97d1326256a7d6c7271f594e6e9cd827ca71b142c2868fa108070f7424a840291230f642fa850d07d503ce42f8f5f1f0a08047bc868701e63eac16b939f03f1217e02182d5030103ce3a38f8504023de4343933b272e06b49ba8df91bf6039c9da818105923e3c7c980d910323e849dc8465276e07e43fc80850d661bec09e80a501e621fc9c6885f0832199c4ad8fa50f52191a079c0f3014a22444c18880a7730f7420186b9271e16b42b08520a76f124424085929033036439c83d90bea143407883eb08ca028c35c87df10314ed67c2820110ca3de29cbcf85276a05f4006803f1eaa080410d93971ef14ed69bf8fa107b24dd47c285e70c0a18247d38fab0436080c10c8f551ef23e6401f93a901220b541648f5f1f1e02bc286803108ca03c41f548c5932223124bfc82f076521a62c6849e90331d74079886912fd2046408857f10314ece1ee8402a763018c2a853af905e1bc29d6c61b0cd94eae30288fd8d0e05f4432c00d03f103c606c88fd10ca224c07853a9807e05e29d3c05d034d4e962e788b1132625429d1c991115d22ce023860b02fd218e43188b292af173c4368956a74300fc0c0539f9f0a003404881811eaa181410d8fa6a6eb4dd47c78f9305360a841518f5f1f564e7602186238c12060202fc3df00be13243118416a70f1a0c3428592a6eb4dd47af829b01be0a440219386a73722bc4c888c0a7330474186537585364dd29cbc8951f4d4e56304873f0302003c14a5393801600340d385d903ed232643288c8a72323144c888d8a71f0f74023860b07fd4e36285850d1f424e2e1ee80470c16100244ac68703f121a64348894a71322c4463c993118d112e0b481bf05d6112a9c3c10502261594095444b8896001c14453858f320c2c29f87c48947004c0fb449d894615f424e53838ad21122441c93f11054e0644088fb930623ea9bfc0470c1605f29bec03f014d4dee348809d03f14de606f93778e7e0a5a9bacf9305420aec7c78fab26e7182439f8297001e06029b8c2910526003c2ea8180a6df076416b8fa51f561c142f5860f0c811ade35b85d30d754db60b3804f0476063244fc9a5113d035e301880e81ab035400980d6a6d71cfc1688784a6d32acc590875716694d9e272863926214d96025861103194d8e39f85fb0efd4d8634381fa920b26244c588f08ceb25dc48246738cea1744339535f8b764d229aed35d0e1e1c34966535da47a1c2491f535ba66e05649acc139003d112e308818e888b112c29d8444a6af20b442c468b8d161a242c953558ad204a29a9c56902554d464a186499332249a323c6490b8a191a9a7c999128511de22784769233117c269486f90de24629a6c10102514d2e2dd840b08ae13bc2665349881613429a3c45709314d163a18296a6873dac7c081bf1f0d1bde34681fa8deb1bdc2ec86f4a6831e841db533f8ad604aa99ec8a3129626b2096c133068e0cca091c12d0a7e048a99dc09b03f14ce647c899312394cde08a813702b14cd637286e701a54cce12d81aaa66317ec335532f8d4e1abc2f2532d86ae0cfc5d9532b861e0dcc994c28105f94c9e140833d05894c9604780930b254c8e2e993218086060298fc0df0529) (ReplayFast.packedGroup 6 0x24fe476896c927b23b44af492391da248a480c8ed1201248649f8920911724fc4454879927e21e246ec96911b9224e4b488929277264449d445593221152442c9911109173e4a985ce9277253c2e7493992aa173a49bc9510b9d15de49d8576926b24f42bb4933926e15da498c9390aed14d64998534921b24c429a4907926a14d222ac90708a9242648484549217242c22a486b921a1152004c86b001121864308008aa9b18440c7c165031d518e2d99462aa9707d42ef81f32a93006414b543f8ac216aca1f5547821e054a411c5b7104514762d6851ca7ef16f49fb54ed8ad653b29a4c4f3269125de3e98976a7cb16fc9f2536b8c124daa9b9c2d126e54e561689394923316ec48c43fb87ba0fea200c3dd08011d16283874481cb142407245258a06149228fc5030a3d148e281852288c70f8423143fd87ba0ff21ffc3dd07fd13362dd84cc882f0f7c20b44cf8b76133a265c5bb099513462dd84d089a716ec269483d8b7a20f241ac5bd106920e62de8838aa8b044c99f41578b7e055a0a8c5bf02a1054e2df8152906f16f441b483b8b7a20eaa60c7d3298151d61d09474a66f16fc99b54c58076126aa2cc7c30f8253143c99458aa87159c33187c4a9f309c4a7c55418fb61f6436c93f5285e1f02a9fc11b075205662df8158aa7b10342a8553b88ae127aa9cc6630f7d05562df8154aa6f51f43d75535875a507aa99c7fb093954c62ed866caa5f166c3e6878d2a1d147628187770a394fde3cf93f6aa5b1ddc3b294268d471a8ca3c552b8a9e049aa94c5bb08161542a93c81b0f9a215c3f386630e8e1f12a92c2bb0586455aa91c50d1dad548634a849ca8131d5ca04551f821e4d4a488c94b1221502628085a906c25022a8ec92b133d546e0898128a8131f9c0769408aa3306148dd55178f2a1f0c3e3876327e954562a68448aa1f1574a87551386321e3c3d755118f1a1f342d483610e9e543e4cb87e6aa1b261c3d5550b82025272a72c4dd29c9542648283ccaa0f13a438b550591ea0f32a81c8ef079954063eb87d50bc953fe2c08591102d240e4c58902a9fb1aa4a7e54bf8ede52fa44ec8f7113953f635185e4a6931b8c9a454fb8fa60ebc4bb54f9830a4652a7bc7670ef2509aa7ac7b1130a268e4d285b71346207aa79c79929e31dbc3e154ef85a61f129fdc7d10b6e0e2c3c8881e91c74fec47154ed8f321f1aa75c7d1071651aaa74c76f0f81539e18c878f0f6151a62b29468a7b716fc1d693daa69316fc06693488a23140428854e5880e10b2a71c7c70c3e1542a70c83f29bf1e543e154bf909652faa6ec2df29ae0b82a6dc7470a41219e004893f10cd51a63bd9468a9b317e42f245218a0616b429054d7808605f2a6ac54d024924ae4a5892a9227269448954d3806a029aa68c5b70f1a1b0c38b882312df505c4b754478f7e511c9fa49778b7a25daa67c4f509395336296852b05fd532e280855901da1d4c2d18512a87f140ca1f53e38a064f8a4bbc8410dc220e24bac97712e9532629f854f0f85531e2d786ad101d53163cb864b0f7d530e2d7880e8a3b0fcc28e54c18b7a20fc3ca8836a97f2044a5f87c2a8d3140c2d69468a68746740ea9342a97f1aa4351944ea97b212ca0a54bb935622fe4bb88bea9731ab4a5bc5af102d52d62819468932f1ebc183c307132d52ce1aa9236a963524c3d754af8a9a152c18454ad8b5a205aa55c4570b2552a6370885a886710cc2a854a78eca1792183c999130d0c16182854f060d529644d894b133d528e3e7874f29430d243f3549f90920f4aa2ed45d0f5551d63d09474a93b044ca4dc565024d51d62de884328e95266280874d0a25525e26080d4a92b1594a21541f8b0215e4a0f54938c92261aa48c84f07ad523e18e87530f5d52360958127006e5152a45c78d27fd52262b4812685fb0bf4a43c33311a652164cc88e2a90714041f2850ea81f1f34a075481806a02aa468c9a511a151fe3739478a8fb505c4c2547b880e24be4d2892f0a6951e63cd879f0bc914862b2852091eb23dc47a54779356245e4bb8916a8eb1f4c41b54738ef616b440954718e9e1eba994c78f06264ca2a37c36507ad51b62ac85a90a021d343f3813f0a2551ae140812ca8d3040429054678abe519631c87b0a84716dc1cc9422a8c7156c27485c2a8c34c9400f545f8faa204aa2ec5310859516e3cc87c2a8b3195c2f286a30fae203aa2bc5ff02f551562df839f28a6015c0ab54538b7e0e7ca1093e5026e007aa28c591102523564c588d4a89f1e5c3c985e4a89b26644cb87e891df23bc4d1544b8b7a0e9c41b859102a551263ed87d90bc9511e28387d90e8951161209250a887140c2d58520a883140c290543f87da1472a1ec5f90d6550ee281851c9293252c4a454398d021c6c7c2543781be0a42a1ac5bd075e1b8441d54338232103c2a853f58cae4fd27d6c61b0bf23eb2a18c6e70dd61792a17c7630ee61792a14c8450f2a16f43af876b0fa650a2a16c7cf06861f9aa15c281251d50a641a94278da61b642f254258ad6049aa11c6c3104150862df839f283f046c0a9541d8ad64fca479c949129623caa0dc5670cc61f1a493d3fb124d50664a09417934a268aa0ac5af0d5a2052a09c35b27d550462db879106fe207aa07c5b70f220e5c40f540d88161122a05c999132d50264cd94010a25)) (q (ReplayFast.packedGroup 6 0x1fa2b4cc0cd02a94ca60849328ad2f177c35a569585020e241a4928ea6530e2499456938b36595ab48c38703d6484212ac1f303f20954b47c7db1079233e28982c5919e0b12b46c25503e55a2e34f87e8acaf1d3cb2b56898e9e1d346b05683ad065a2cb4491d5043a4012b45c1fd042608448055689840a081c8105683ad0644ec7ee820b22415a0eb418fdb042e449ab43c1fd042a08449015685840a08249275683840207fc7f15681a4a640bc10591e2acff59fc1cc838f187559fe60a839119e159eeb3d838b072e305ab3ec63929a159ee1c98387072a3182aafc4072abd59e6a3e87b0acef1e44a0cc8232832170ab3ac61f0c3a1542b39c5970a2559c6a498512ac7717ecb1d566f85022b12b36c20504224792b35c6bd09aa132ab34c7911347268c2e156678c0a0602b32c5bf0b7a0ee2b31c78d0f1e2b32b30c5972961597ea8e93eaacbb1d4c55a55378f9a54dc40f565b931a170ab2cc78d0f1e3642467c92b119d501e1a49406acaf265ca515655aa6e4feab29c08102264d4ab28c7791021593e370883aac9b1ab49a3564b8f9a0e44aa993fd103d592637088389347268c4a056479136239ab22c74d0f5d55063ca88372a8220eab21c62103555906a0587e6ac7f1b0c411563d812e007a7c9c0971f2558ee2fc8810ac73033426956378f9a5022b1ac6871ea958ce3e8838f103d58c604881f6ac5f1b8c27884ceac5b0f842c9562b8c121dfab14c3e30935589e428941aac4b1b7c26556238eae24e2b10c799108e52841d087c7106e20ec3b9861b2891587e30d85fb0bc9568e1c795a2ac3b025c0fb561b8f1a1ebab0cc19103c1198632a86610bc9585e34085e4a9bf06440f254a1908e537a49cc7cf294123fe49c88ff07cd585633083ef0881584e12d86f2ac2319a43e3560f838a4912933d2670a1a438ab06c6e90dca1792b05c60307fd582609c80c302a1581e0598150ac0b105c2a85603a9261eaab00c109281e1e4448689a8abff17ec99895fd8bb61e02afdc60707f557e619988e991d22682afbc45b094157d639e8780abe7044404155f1811a029aaf7c3130f5d57b620584caabd7044c09555e9a65e540440755e78ae611e2af2c08102451a8e35486a2abc7113c47655e180820ff2aefc58f093d53a633294e8abbb0104aedc607080157662039454abaf15acaeac6650f8d55a62cb855509c60f94ab455d38cca1f02ae8c4010c06127aa2cc84b28b1573e0ac95cd8182031c00f55cb8c7a539a9a3c4f1268d572642287950f8d571e34a8718ab8b20fc3e995c38f2a20d2a6ac53b29a921ae3c89562801321ac00455c18cbe1792a2ec90312665172adfc60b27654d8e16e936305c956f62a7812aab77245c4a355b9821e04aaadbc6810d6956d61f18747287556562b085ad0d5a13d49f183ed2b2956ce1d68152ab631ab427a84990b1a205aa58d4b10a2556be02083feab5b54743f15477896651dc40e55ab8a9e054a216c903085956a608d87a1075a0c22ad3c7a1075a20f2acdc78d2b355696a8085928157123c05555a38d862082ad0c7cd1039567e3e2862d0859567629987aeab371b0440e55998322034aacbc03b006a1272acac499093a116cac9c03d014d56461d4954eab1f1e741468744ab1b15cc40e558ba64a02aa29ac5350cea10b2ac4c5e52b0f117436a84caab0b269ca059552ab071f34ac0c78d103955fe2ed877eaafb1f44263c78d103d118e34584c708c555eea808812aaf3116c24d557780760ff2a2ec74d0c725172abac6010d65045e08e8116aa6750fc1f69532aae71f343f15351a6a2143aab8c7f90b2555be4689328aab7165c3a9955aaadb12dca3b8820aad70ebca6055698a2219244a185c292f324d44d6486f89661c444378978aacf045400f55658f1a558e3e6881eaac3163c269555f921a26a425d555d8e8e1a543f5478988ae132a3c1c7890baa1e0aaadc5c326a2144a072c11501c955664338938aaaf1e8441b55558bfa0ffaaa9c5a90f9e0d3c3f355518322099aaa7c19106194e660cb9398aa5b1a6438855278d1a07e2a92c0470c160602a8bc7d31069543ea968834a8ab113c2595453859e07641855433808a0ffaa11c6c3072a208aa09c191060911f623e8592a7eb1f34a1153f18f321f129b2c85d10e54d6e2058440a69b00dc01d851ea64f04744d2c05b0aa126661fa943a9327180430187bf0a96110208bc117003d11d623a84b31226243a4c8c7df2a4d2066151881893171d849f849898ad6545a4c1c59b2a1d25f608d945292db046ca2a49698b7e4d6a4b0c84527e9257e187932692ab0b04a9249538b52504a4a5c5bf286523de0e09364904b15949a6418982ca0622144c169051106360b2818c831705940c543e787b20f9a1f4c3d907d10fae1ec83ea896b16d425a45138a02144a287c5010a1d170e2d985c2903f16dc40f414b8b72052a410c5b7104120762db881c897716dc41244b98b6a12ea25bc5b5097112ce2da84b282df16d425b416382c605ba474c8f711d124d64a58934920f252c483489b9296226a430c98310c121d64c18874926f264c49b49099326242242ec99310b925464c9897c91f3264c47c488f9326223a453c993114d253e4c98960921b262c486493393162622466c98b119924c64cc893091db269449948e1934a2382435c8ed10d5) (q (ReplayFast.packedGroup 6 0x1a6c38a568d812e5a32be2d7b10dba224472ed7c51cba3a841088e4a9cbb07fc72e57c59d8239441028e989e23004c05346dd9e221b74108821f1da11b7672882191cd9100e020860308051b5e36e86d70bc95e86bc597a0af8707cc0fa800d2f795f06048936091ef059447b419383260192bdfc1f90bc2007a72ec1fd1cb93c467888ec1042a3972b94c03f2e515ef62e9817caf7702440f957b98bfe5ede01f817caf6b3af410d8efaaf6718840d257b1af62384470d82111c0d5ec6bd88e51042e3972bd8c213043a3b02bd7c2d90f855eb63328856af5717fc0ee97a9807205f2bcfc1db2f3d5e9e45597a590f201a2bd1c5d90d695e862df8a571e432bac0ae8a389def18940d44e8582ba317273fce851cfd3b0e1ce83d09d1b3c847614e859d1a3a140dd8ef69d1b06dc0e88e8c9e433bc40e88f20af3f1884bcec05903515e6e54b8e61949e05745184dff835a3bc473081b1039607246ff57998c4a0692744c05d034539fe73f8ecd037e3af26ffcdff1d115e5e01b80829bff06940d1862100b237fabcac05903455e4e02c8cdd8c42069a667c5bb0b7a333c64e85bb0b7a333c3628cd0999f1b0c3608c96993716ec2de8cdd19361b246675791809201a2bc7c37107a15e2e2df978a9b67156c6d9578baf125e2cbc6c16114c15e2ebc485bf14595e260ad815f14855e1e1c2837f06f230ea604c15d18115e160259776af0718940d3578185e2062abbfc04b031d5df6382977b8c1e190abbcc04f048a5dde30b818caeeb107457157438eea5d0abb9ccbf069e32c2bb8c93d11715dbe02b80d0aedb18949d345338a663bdc75e81c71cb15dae31d82712ed30c6491e57678ad61f1a734c2b3056e45c2299c5331d9a072c72845338386074473442fb83a2072c8a342f985f614cc17c5765812e09340fb5381805e0f9c9c080a4ac271a04312871f0982584abb1c439271d5d86480887aa1cb5d8487282bd22955d8615382a52171376e42694f09baf1b2441044b5880e137425a4dd59bae375426e8ddaaebf0adc1509136aebb5d7415b82a122a15d768af82ab2511374e27384e109d2374a6ebc4d909c6375abadc6810d615d662b185ad0eda50ea36dc6db0822132aad2c5af2b495d5e21e85fd00761002ba1c56b0202510cba18522aeab17e430087beaea7156c26e85c2aea3037404a801eae9f156cba6c59b0b85568e3e895a2ae9713843608529103a14ac29885c32b7612ca294c9ab135a245c4a484b30a52170aba4c55b09d2268aba3d0212276088492757458cbe1f12ba1c79902265d063e28129259300ec2fe843d07fd4b1e964923b0e164b1ab9fc6872e7b181435a4cc38c7618e46615705807e02ba7b3d70522ba446c0de8f66ae0b5c140d881c91ee55c167ca81b323553dae4ba89469ec3180c303881096bb2f4c31d8b5c99472d8c31c8b5c993f328c31c8c9e839b07340e381bb03a63d820e6d705039a06d47b55705ae0a3d8ab9dd149043a40c2b9cd147043a40bab9bc00f01515cd6b9a920122d607f49265735ae6a07fc108912cae6b450410291dcac631a34b184fe99fd245ac826821324993fa6b9a902904223fa2b9ac21d042e4502b99c5af0d5e2052b98d73122d2081c8255731841608147f3572fa3fe404410e912aae5b0b94512c0df0531284e512863914255cae01c97298c0a05f250eca231426137c50e572782ba315ab92c60902f55c8e51b80a315a55c8610d920cae3f4afcb62903eae3b093c7cc571ba46a491415182a1053e4a04871939d2291035e2d6877701ae50ea196d22724720cb48e9570383d65c0a8c0d1332302080c8a357199fde460410d9146ae2f45247f8821b23055c560b6831f22c55c4e9bd868d2e234cec2c9570f84da475ab2dd65b0f615c3667581eb1a6d5c2e51b970982ba2952b83c07b00ea007ab82c1c122255c0e1349120ae0335b46d582811b195bfe0ae8ba4adfb05745da5123a2465bf491781fd22a15bf61018209226d5bee00c8104a24747ac8e8821522455b2e99296cb014d5be642183d4adef50ec08256f5adea5bdc8a982bb216d5bde15c82b721d55bd694590e50586452ab79d6f31fbe07f480e56f3840e080489b56f1a00e47441099122addf18140bd56ed807a0412b75c5a701460512b74c61d0f495b9e2d686a90eee203ab72c5990b855b8e2cc84e70b855b8606480c3003d5b7e0218524adbb010c023851eaa1f2054a878812adb7193c36e8734adb315cc25956d782ae163c2a684d2adab18043c056d38dc220ec41c853d0f3e15fc28f94410c0e5122b68c62903555b3e20984ccad9b117c00f53e38ac24f8ab65c03d0082147aa87c7d30d46543ab64c5f903c50466b57815702aa04649ac56c7a8f220eab62c03f2ccd5b0e3e787e6ad83023406956bfa89251fe41b947f10715af62ea8292ad771f444d156b98a7e153422356b7842a44a2b5ad6af05215ace2ef8784ad631e34b3056af826e04540a940e5826e0392b56c13506921f3cb4e48d787120424994813511ae228c0a542c5a99603b41a3828105895aae321806d2d5321e44ae56a7a9d6238c9fd55678232559ab4ec2810712521c9945107ad3a441ab2ac78f2ca95a963c7878d17515a8e2c0857f074e56acb50c3a7106d5a7e1d18156a8f716d4a3d45358b6a101c29a569d827e4bcab4dc7cf0d32) (ReplayFast.packedGroup 6 0x63863bb944090cf219c45b58df882a18aac6ec44f122623b4c6dc52f28a963661c0837719f9635e1c68d04abfb1744afe58d5a5760af48b050e5a1ca455c94182ab21dd634eafc89389bd361343a98de8b1a318a40d458cf8bae177433658cd8bba178c3d28ca2afeb178c2f083e12fe9632e2eb85dd0cd56326b3a866aa787077c9e181e6afd317741ef85e107c25fa2a58c5592961631e12581e09b175ab46c558c580f6048ac61c3a52c9d630618683050f3a0a5aadfc0472b7d62fe38f88348aef24342bb58bd9ec20feac5dc04302fd62e60219666ae5b5cb416f58b7811a033ac5ac5d30baa1f72c59c0df052d59e63c684c70c7659e2c58c73b0f0217443d258af834606940308628b15b02740fd56978baa5a5ac55d37b0b253d1610891829937326c7a258a98a7a14fc18558a783ce077c3109330b14b0f5c1e883a110a5327e37d863b193d555621b9554a9331564a4c58a38a7a14fc18458718a7e14f4c38830ab1431cf43ee589f8ba6177c3c047e38f9a1f8aaabc3a12aad62762e985df0efd626e1808298b13348fc966870525a5625e303804127656256136924eb1275d7487890bd31230a7c874588f8f4220eac46c7cf0f9a36ba3f1c7e32ac9622e29c8592b0a71cfcc2958898c02180c2924dd98ab2157c6ec4529889e136436485291045103e2078448b10f1a1c0fa588589b25b92c41c84907ad620642483d4b0ff18240bf587d8c021dfac3dd20923ca084489a58798826134ac3bc7d3102961d631e8cb2b0e716ec2059374b0e3065c00f586f812e099ac36c1eb23c961ae4ca9417281d61a618f87aeb0cf15742cc875326a161960f59208b09f613c4ca5861b0ba0d340f59860b0c70e3c4d1585d8f9e6172c1ed83d243161864748334b0bf0e44abe549f8742527ac2ec34d2d15616e3c69632b0b31f344d15857863e29faaf7c78f2bdd615602c8082a6a3138c1f293510b85614e3048780b0a3133c269840b09fd613ea0b9564b09b1d343a78d62ad67174cb59584b89c62bf2c24c3a52df1611e1a2984583d60cd29a6d34d02495e1e31c863b14e935f61be83771af94d76bc3935d18c1610e1aa874f0fcd579e2b795e6b083113c2039476b07f193c32d94489b87450cb3d91de9b0b1e3c3c68d849a7b370c3a7874d1a79370e6a187531b8560f68fa87a9244160ee0fc85d30301328e1ef85050aa12d765ae863d194560e62cc9462b06f16f428185ad0fa64c92c1ac9e102be27bac19d789145960c629b8545024946068c09831042a07f49105831a4f208248f1582fa05e14347e45213b05e086c1009212b05f498c10791d8a47748ec84784ad248160b62e985d90ce160ae29b8545024d54ae29e952a80cb04440324193881e064ac14cfd31f8608547e458278a86141c14b830a9433044c50c812aae430804b905825a492494c28690d6b04743dc96d850d25c56086c1083c707964952c10d24507924af2c0fd81f078e0f041e59246b03f607c91c83c92565607e1e183bd246d607696c90f50a1a4b129aec37726b9606e22484430bfa4ecac0cc9a7290a0ccac0bc5010b3e24c22e7c9ed003d01ce46485ce80e301c400080728f5b1eb429587b2b02b2614a0b9810afe71564bf956b187561e84089954ead3b0b9416e873f053103160628918a8ef1e343e886c128ed5a6e19f827907995a1608d83a902ad4d761b9837918994b1e9ae92c6acff1574b5855b18b4a5a6aaadc1352d39095604b8254a8cb156ca324dd58b5e56c2667c55d2ab5264e2fc8992931321144c44c9b999e326a6e9cdd31ba9508e3c89422822b04540a84e69857639a2b3dc1fd2d0953a6b3f881b2cf5115642594e887b70f6c22a490b87b6242a484c3db121160262de9808b00f0d94c0355ad8b2e56b2198c6070661604e3e69410ae0b0244b8255b3823656ca9e2c24f27894e7616d939c8a3b158428e58118fa20de426356cd8d825b6441044d189a2133c20996ccb01f518c274894712ea1c623cdc79f0f365124a138838a6eb140c9ba44b389ba101c25944638b26026423149978f1a265c9f5580d822602044124475889e11d2c05c2e505ba1cfc3bf58098a0a0f7c2b587950aa1601e426876f1021601690b926b03fe4bb2514c85107ad286629e830a942b285450c869d145160063ab9800b00715542d0874d300324a42894a158d3e1a6c50a47e3934e502c3f157ff873a099abfec37107a95fee3ca88472ecd5fe642383a507a95fde1ee85e30bae159428f943b02021e02bfac7dd0b255fce3a68f66afe315aca5057ef823e1542988d31124d21c0498957ed8f1a5aeabf5d6f521e60a7c85f57e98de2134a501c6c50d82280abf3c5490b25284e5098a22ae630f741ef8569088d5ae6b5c9352ae5f5cc4b9757e5936a05744eb57e38022006c05357e1853e5f7ebee91f5042a474abeec1fd041248fabedc89d02895f662b2851eafaf16f428283df2f971e84be557d587ba0f842d786ad09415f4e80f904104064022be8c56b29e55f3e2b1851eaf9b15ac28283df0f325f2e0898550af93046c18657c787424fb2b08c5672c215d6e3b7856b29c1570642295c28d635d6c3588683106956b62aa85c29ecf1684ad685128aeb13cc9ad41cd839a3d9a198c51b08010cbe1988575065d1fb632995c08d13186c34485e48fcb1f942b787ec8e2b)))) (q (q (ReplayFast.packedGroup 6 0x7ac1a2828123d167ce1a2828102da4532775d9b11dd512de4899417096d66ae3cb87930bca4fbccd559f18ad61f0a3c0c7872f9e1e02cf7c2c91f4e0a5c00c983ab3db013c118818ca2bb44e48ae81bb222942e685c82af22c15d1ecf697470422084c8275747b3da40ac10e9746b3db087c1108215204166eecf699bb1fba088cba359bb843266eacf6d1431fd6085c8b659eb8c525812cf4c68f03e9679e36b872ea6b713bc9ad59e58b6a1664af1510fa21e4b6415b9186b3c7140c2838786b3c31e8441e44b7896e05bc298958cb3bf043c0ab4c2b970e34fc0ae8c2a9f4f003c0068fa703f1677621183e6a1e70a4414980150bb606aa877d0ef21e60afc85c59db8f2a2114aeb53ff8a564ffab49c55d2d2558aeb1582e0b3b3044c9a9807d12d965062cd855d0f1a55944d187e313521c24ca059d7a696589412d825d06196756a1494c68ca319743289448b303212ca0d535d8b3664da4ccc7710ac626620c9c07903250e161c2935c9327159c4c95649874a5922b39c5552ce562b62aa99809bb315746ec4115826e04529c6c69131593d96180824b1eca4e340fd4819805e2062b65c5032d9551762ab945cae370a6cb8d56618ab25982aa0c8452a8158062db9600b28b651424d58c38f2a211cc6159d388b21a4ace8c76d287d672e2b199cab39f0b44ce6c73f0f0d672e426876d28b5181ebab803b0802181c3e259c989e2126ace3c7c5338b1cb4393849cb3871aac39b59c18dc25702cdfc6090f0d66f61af99aeb377086c7f159b98f2e1f1acdbc757324560062cd8555300166d60ca81e4b3671f343f459b18a12141c14a5879904614c4b664dbd88ae61e26d8cdb11b7a36da6d8c4e91b6159264249648b35f1a6c3f44991a836159c4c859ad8ac6510aba2d42f2e8966ae32b87c0b353153418659a18cb266829b1d36303cd669e1c68d76b34b0e64ab259a38b36528acd0c64d0bc911e634f8478b2b365643b385e50ef26562b16c5052c59667e10591e4b33b166c3f4599ba6fe182cc7f8400ac5758ac16e5991b3222b8acccc6390e21665e250849d08ae13f2ccad2f7240e080c929599389ba2b9ac5fc72b317d546e03a951ab32313a4576598f8b364faacc6c6ad09ea1262c34c78d30d1662e578946915d1662634a8712b30f115c26759858ea657bacc1d34f0fd166062cb850eb2ff14242838298b233115cc8c84d2b26f1f3c34d9936a8e30c74a38597d88ae13c424f54ab8b7652aa1fbc3f70a3d58be22b962eb2f7190c1f3997991f2256acbbc1eb04da4792cbac74d0f55589622b84ef2bd9524e22b84f12c491eb63a994cb29261eb2cb9c4e9199d36f62748dbcb01f18e4c075965b2ca269ab01d6030a2536c62708db0913b24b444e996eb2e315140889460a9a309c4a68441188221542cb7c35d2dd54cf699e814ab2db59d433645298b3214a2b38c55d0b2e1d4cb38984cb2d718eca7359698fa62104a0a54f78fa62104a6394f71069659e48689448f371e6c41b5965a90a0cd26dec4dd1b79658e30193b2b2c3037c0218104866301141985365a6ca01a21c0c37d0701657e0f281df0cb60602adec53d2b79657649f88b8aa0f18e4a8354f58f1a53d2cadc04302f16566ac79957a65e205a8bbc16d22ed35f64538162870b0e146be595581d65562ca9c1b92f09654631d827b0e2d64863b29920a95b1deca5654c790821f4ca6346758cea251aca7c31f2a2165360508144b29701740d459498c061804a1d59478e9e57baca2c6030d65369e31c863d1979368e2ec86b29b3f367c27484dd1b4d367e6cf84e11b4564ee09a87cf3275650e1d09880b28324cc3d55629929224ac2e1850f09aa58a2c9fc687267564f6ab28927293163ce34d98f328c564ee1c681eb069a1a6c19a88e90fd164e634a97d3041e086c8e9592386be648ac9bc34d0fd164d61f6849ab2670cec1e85931933e2524a31592f80ae007ab22c5592c89572e2af95cab25b0b540ef592b96462c041f28b0eaba3574424d592980f603f409157bd891257820fbc03f01225ef40fb542d8e9a50b2a54c7a1075652a21c0c38119e124d649a88e6b1e763cc4a159278a9a04aac92c27504f229faa90c0a12a41648e34d87e4abb3135caec5921a86263c2c8fc1910f420eac18654998b425262c8ec15f17f1646e26f8716b23315042c95917ad5a2e8ac8ac20f24b1644e3c1858d0afe57d41fa86010931644637098f0b21f0d4c5dc53bf8a3e4efca20559d8a5a5672213c6390abe24cc213853128cd613618f984cb21b18ec31c8cb6b2172a941898abab21333acb588ca09bcb3794b448d6eb20f1e8ca9e59058b7a044c3d0937508624d521fdd3070c060feac81c27507996406c0888ef2d3563fe08998fd81024d52c7dc5a52859379614d96890ea63792c7cc7790ece1792a5dd4bb04914b161f292c4b1ef4fdc33558f590c62202c26c63b0f595676499959c9bd33c5c76b82191e8535d66f4984d1ae94e5e1ef9396b1e7502c3f255b58c0617e422047b390fe21ca213c93312061eccada8426b1e31e841d5883cb1df1e841d5964eb1db199c39858eb84da2a32c74c1fd22e51ebe3c783170f5d639e2fc866ab02f113cc0b585d8b4a61729efc8f700964f7ac05c2e50c02602ac72c74d0fcd638e3bc8767286152a641b94a9107961863e785a530c1) (q (ReplayFast.packedGroup 6 0x2c8c56b834f12d968f61d383d092db25b452f815d163925b609985a934462ba44e8810f34762c84d10856b284a2c94095803712da2b0c43588e329d568ee3e79a2315d2528c3a7899531a657e4a0b8ac304fe131c1cf93ed164943b656b9a2315d243b45909a1f2be62c943e884c7134e52145209a3982660d2cc2250ed963a68d487689a7290a688c5749a21164a15ac4268ad713a2043c093812b006e25b45618a4129d651bc5565a3786ca52fa8e0cf27315e4702876da2315d26884592856b109a2b5c11389d127f6568cb198ac3163e1e2c08994f32bae687c1cf90ed02ad68d6d0d8a5eb4671f3c1a69844b4631f3c1a78133066568be92283cf247152fe2b594beb45b03340ac5a2b83222a52d14d3db33bf1644ad944b99262245c29784b893c7278ccef5a2780c6069ad12c9610fb25702b49c78f2d25688e58e8161148157e63e795f90fcd634e3e782810692634ad10cd55343f297cd0ecb1d3437057452044b7896e2502d0cc355061e0f3230ec8130f821f0c30e9500b42f4a648b9829f25796856088807726a523be47793fab42751e4a8b558789e24d1cac386db34231aac2f25a0f8bf21f02d06c11b02a5682626c96e533ca250247fc3d911fd68163ca883ab11362242929441092a1584ad758c5905e097437a446188c21a4c2c8809eaf1b194441e566f8bfa10028a9c46d083e0f9a875c6ff095a13aa861c43d2cdd3f16053808f02a13f0e1608f21af123c82160c2c12f1a295a160d83316890af6009800d01050a9e15382c1027a04fc7fc81af20410a9e1538fc3028242ea153c2a70282435c0d790c2854f3f240d78fc4854b0a9c15e98c5057e0a9487542c1827a04fc7f142a7b40a0a9c8b882af22990a9e15382c122a5681685b90bb055242fac62c2bd21ce0ab487d42bd85860af41559296b0f31ce414458418bde058abedc2eb17195d860d88162ad33046ccf096898b220562b37c5fd0ce1596e2b49397003e01dc221564787465a62af9c3a72df156664a09571a82e568a94fc1eb04da47520a4d41712261b0425b814930f14986b238144a37f015cb6050ed873e046caa381371a8e630429e93a70612176c14b4de5824e57cc0914d71954a05845574d6d9ada0adc155928c9adb43d414f90ec81df03640774d6b95b259bc5574d699f3e108c9744d67881a111a6b1c0150032034a496d7db1259358606e813a9abf1574b2d4d5d96aa24cccb54d5783ce078402c81aa971b4e8c462977f0b920a22038c5ed084601c4bb083e6925324a429e8d55021e0e9c0a985812d5e5be46a3952b00225fdc0824a05874e62024f1cd4702a524a66aa8ab31252043c1d381532df2512c4248d57140a2e444f18b95171e2e0c5c6859b0f1e1d346ac8b890ad2351a6acc55d0c72518c4c687aa940b0e9cb7c8ab51aaa0e9cb7c8d570f062acc494810f02a6164441e8fa92d5e0a4440d8d591a523584b448a050f1e554c1c3899b237e4a7c49982eb2c8935666ab83a7021e054ca2588491aaa35645594d5b933e2524ad64d598b5226fc5568ab10e9a554c4cf89491a8e518c2b48aa69aaf043c1d381530b2220f42c5858127ca5abc2df8565269a15449cb805e9aab043c42387952895354ea258d518a7a351a6a7c9431a9b502c9ae4a05821e054c2c885812d5e35c45028b8f19d65be46a495cd2c9235bc6b6934d1ad65a246b095530ab2267c4cd892b12665264cb580e7318a32826a4c56b1a8f04ac0938057006e5d426a2c0391a6b17fc0bf4d3386da0f4a698d485065d33a604b81f299cf1424281810499cb2034ab84c9f8246217c0f34929873e0f54a108137021e0e7c09c815731820174d029a09003e327c01b95bd06120a5c2ed85d50256154c29d8045008600f407399d90b1e160467289290cd61c84338872d09965662672d421021e0e7c09c813702ae630402e9a053412007c64f80372b7a04ac2a98045007a039ccec85910b1e04bc2c08d4f1086213c6728ce70942200c1e84ce79aaa35146998d5d1ab2165c3c687d12e92518c1c7894119ce505c06695810d82354a672c59919ca34d46a48d691ac6138c3c687d12e9261041c78d5f019a33a2672c5990a0255a46988d511a9a1e343e884e70b86268c4a0838f33ca33940668d469a9f352c6ad8d67171235246988d571a9d359e27196e52ad2250c6b38d35171a22641a796ea9ab735546ad8b8b1a66355e3e7834f3005352e24d84a12c261cac41e88529253352c69b8b8f1ac2168c6ab8de51ade144c3e7834f1251355e4278d6b0c720f444278d6b1006079c2508ca104ee355c1f29260993f508409c8137021e0e7c0ab98c100ba6814d04801f33b254ac091830900f60a5c2ea85db0ce24e9c066825b07aa0f445578c9f06d9682e3d4905e993f213c40184fd2b2e374c5588c9f262168262f18011052e0414d03d52b06116816087839f02ae508409b98c100ba16049a689bf12f94d362b280ff2699680e09a81090712052ab73c7d310824f6aa53c5ad2dce529c40758bb85b662ead00c04933ff008c03659fd8bd2184421287090c8567ee2f688f707ce66ee47c88b0ae8f5d1ccdd586f83ea61bc0fc54b58aca52d2bc0c1b72f014aee34781f8a5174aec8a9929705624a2a95dd9fb22e20a7c95d59fb853a0a948b059f9868a07ac8f459f78622061414091a2b3eb) (ReplayFast.packedGroup 6 0x5a5ad4ec39f07a96a6e2ed87a3052e0c22d4cc5ad0ac61db4a2c42c58ea60c4c16259dd80526772d4bc3652921670e36986928cb31964ce15a9587420c32d49c7950ace19443e35a91a356071c8ca51a385ce061418882812f32468ad12c795344a5d9a375c7950dd56a3e8cb909104764752bccc5bd2f3262bc2c495c2ac17121cb0555ab874e5924a1a85912b55521ea4382f8b51b0694bcc879f2a2d5a860ab81550a9e1644b505a8b834a3a240d185dd00160462d44c5650b7e043cb4f934d319a5732d43c8e511aa0be2b16c01b003a04ecb165a8589e657b2d41d7252dbe05e2a15c3732855543e2d687d32a1d6a063b09426b4ff17e438d86b28c8f0124211806d2d52191ad3ec2a330f14db611d804f26da02ec44588b68c7f17b420e870307ce65e431f555589125552d3dc87100d169e637f8617095a02f4366893f111901ae02480290be2107c0359152b4ef1594a1d5a7582265222bedc0d92fb569ce2d596deb4571844d155a718076582ad37ca330e9e2922d36cb0d0146291ad35c5df0d71145642f82d734ce1e1c3c085152db969a64bd81ef12754d161649344b4cf0b5c3115a6583ae048ad31d5cd12d16986c94801eb4bf4dfc2915845867e6112d2ecd71171d696e42883d4adbf011cb6f5a59ab661644ad3536f8f3215aca76936f0f85695e3d0830cb1030e94c40556d8d9255b225bc4b72b595416a82894ca88f1e54a235a558f2212ca25ac55d09ba695425a8913122e25044d585c30ade131ad2ac55d0f1a15cc2b689a2a99b2354a6655378e9a1e34a9b568b9d763adc1758e7c86fb0df41c48d98ab1f1f54ac7558d8b520d8cb4544b3aea61b244a08913282e56342595a53871e68e2a50c5630eea5282d28c775335968ee3349a3ab49f16b42c959198b5e6462a52d4a50289693603d8128ad3f043cb4f5a4b8072048ad24c38f348f269ca429a388dd70e942b586ea8a530e0c2945a45ac4a09749a55a438ace54a2d1dc567089165b62ff996cb1771824c5d5a358aa210d409559dd8bda6772d15c18d2ee21902d11d2fd241208f48dd5a21875e033441e858d0b22134c2a68158960f0a8c58354b18ea652c2d0fc5a10e9a522abd6d3e72f5a1f12c77c84931dd67363cc856b29da1f0c2fd99ccb43b66c498f9a1b8e86164acd7c08126a565c608680f72849649602e824d03455c469bd86872e215f2e1b2884d07ad567614f92acaadf0164bcb5369821e054217ec7cf0e9e0d5418e82810f1e0bf42b898432cae2654296956e85fb1e3c19982fd2b3a2392623cc3318b60a046235273b24a305e539827715d90e061c08c1718760dd460a4c1786e60dec60b406b920221ec035516d8ce649ca6f6c5bd2f95269608889a487030ddc1c04de7841e44826d1c5d11b453706c4e95749aeb4da48b6896c9a8334f46e88dc10eae35026b9cd751bda35cc3ab8de6983333ec60c838919e56356089810f076159ee24786b6acbb0434cb8516d8e9a597289dd9e91f3220d2893d1272d0e59ec8ea5127a27645b41019126aca3158c2d6861caa3b1d34aa9951d2931561e95e9173036246ea9c8c0812a3d4d8e09c8150a1df02b42d793249aa7003c14c4d4d873e0a626a4d2ff0f524bca592c48f01592556877895531a92c8e15f914a963f0aa49454b1d963a0a8c15c914c963b455c15692828d531aa4b2846d58daa57b2589d7670bf65fc2583c327272261e257cc2330d992ba63c68d5895af1e641844ac380f603f40b89362952b16a41b199ae94bf5074aa28037020929069fe95b092db25b458e49d1871e68cc471963292db686c52f896d164a688c5748a952df22c8c2cd8a41163e2b5c4e89547021e055c6a3856915f2353ca314a9592da2c94d118ae9074e68d2520c96d164a688c574884913a268d41d3810f2a8e354c0ab496d95ae25b4561879107161f44d118ae913a22c1c54a8a4102ba167452f83a3021e551c0ab8d47019a154c2b48b131346137457c4b0795ae25b456193fb134e52141c587d1148268e456b496d9a9a2c7cd1a811334462ba44b68ad713a20e7ccec954702ae4f94a0f8af90b1e16446a38d490a7614f4186830900ba0a344be80fd024600d401d90ed06ca2c8cb728b071a96561c59080d2adcb156c271985d269f4d3cb7250ed873e0f426a6da2315d225b46a68b2306ca43b47618a94a1db43b456b4d4d95ae35345568a949a9b1bec40d87df1a9a214cd118b2115d135366a69a1f1529353656b8aadab4629ee6a689a692db2b5cd118ae9155a687453d9a21164a2c74d0f8a95071e25b45205a1fb4462ba408989d1073a686c52f9421289735240ab46eb908e20eca5088370f8e1bac2fd944896430e741ea4a7b9642687c58e9a2b16462b5c5569a1d28962c943c69a2315d20e7c08d89d133b25abc0ab8af9318229ec54a90ed871e43b253dca410b3a06440668a7b16260c7c31e84dd1abd68ae56b8aad343a512c592855d34462ba4520859d068e04cc1cf811b2a220c7cb579a3b318229ec1c79a2aa8971574d118ae91482167408d89d12be61e8459194a3133e512c4a499d91092170c57c84e9163d68765568ad71586687452f8a4102660d1cd228b21163a0c4cd118ae92d262c8caf99a42b48b2ab456b8a41068e04ccd118ae915866884d21cb2534831f441c59a3f850260649fd496da1da))) (q (ReplayFast.packedGroup 6 0x15e42c0909f192158b64b68669003a58b42b28c912d3319a400e85bf021e57ccc66839f355158b64b697f70aca26e42c085792d46427ea10909e944328843a68a2aabb306141349188a26348148f08211226144ae8ff91db042244aaaaed50d285954563a68ca2aa1b0c1cb2254eb8ad237b29a8d6e32b7657628dec4fd2ba1458608d991ea17313846a7974ea13f043cc66509da412495410192f8a1030dd4c224f418b565fda79bc50507be15946f64f338aba166c71acd4f0b8538c63e9962c9bb70eb4b4c4ca38fce502ca8645cf8aaa4d42255d1612dea0a8c15690b881a349441959230803b273c2da83dd0bc2178c00e801b0bba005c2b580d105ce0a6433485cf192216fc6aa810f19461e2c4eb89b513be04cc3e8838b1c6212eca7589a7137e502cbf5896d0a021554498844f139a38d411381ab01a61be46ed84ab134538d64da83dd00220f842f085d71326054c0ab85812be25f2c250849b06962774359872b0e521c7caae4e319aaa277c4e786c90d82264c4ec88513551376e84e909f05d64202648d7e513712c8e648913d225208047f24a1da37a0bac9604a15a516280c5918b1c94074a2c15a8b1c8cd369e44e440d1b4f227242b589cf0bc214141ef801b0bba005cd528a15138237b4be687992a2a0e74d7180d103f61be433484fd1406287426e84e115f919a604086692e61280e79b8e311d52280c1208a98942b6a944e0856b139e0f7400883e10bc2178c282801d07be006c2ee85d7002e044c6f697cd0f325454184830d0af2034414b81911bb61be40539ae30d66128427d8a151e8238d42568f32b5c72144aeb5aa98036005c0879a9f01a6055ad52daa535522702d70c84734096aa600885e3003a175c08997cd0f320c2414b817d2f8a0b2ca0e5aa59382178c00e85dd002e044cbe68799283a0e740d3830b052e0b2c16797c4943f21442b58799283a6a94d54945a8b9f173c4f785a90b46287a4fdc15d13f62804d6dc34f2b61173e2cd85ceb3cb0db41eb4a1b826a04cc4f0452789c2286c5159ad913ea04cc1a799e52b62149c9a757e3a9925092bead7e32fa96b663e887cf145569e6d3c89d6b5af0c5413d83ccb58f0de451345cf8b3a165c2e75a7982c226d2d1bc10f3011289e3e886c11041287e1ee8a272eb2287a2e7c3dd0022007400d80170b9e5d644f959cf875a5302a1ac795108a50d2bf5c7750a4715942915161adea5fac15082ab22c135160ee8d44aa2b1e642df811b194553962c485830aa151be2ad94e499233244109820723ad324681181fd20191b4634397648d9f057464845c78d9e171c3684d5b8b5a50ea692c0a31621348e30085e49a4319e4d3c4d17a70e50f2680c04305aa05e267bd3530ad25452677c609339d2a7e164983a9523166c6ad96229327264ca37839f07460e9c1b88a9f19ea33f468f8a911a312a7e1d183a7153e0e8ca378a9913260e8c1cf8a8b151229ee53d93fa96a704049f14a9196f221ac2d48a8f934e502cc9b4993a8de0e8c54c8993151e2a44a37839f07460e9c1b8810f28d22d4c67a8cfd1a3e6b645bc4b5395162d4c5449adb153d2d4e2ae8b8116da2dac3e8831329ea2d4c31c99af16e52a461d18a9c951f264c1cf83a3074e0dc45478d011a42349467c810f284a04045bf9ac719dd2a3e1cf83a3074e0dc45478cff19ee348ca349ae0951f5d641ee876d109a16b49f387c12b7a1e4c3cb85fd2bd24b224c9d46f07462a641d183a7153e0e8cd719ad7153a0e7c1d19a371326345cbe58cf693270d9426a84e709d226f454d8a91151e2134c03876f0b5e159c4c9861c9a2f345c9fd97cb19fd345e4d689492b5a5f2c68b5a3787462a1c1d1839f06e268dc5449ac714616b8e1d19ae535c62a2ad72c55d0ab23452d71c96d06e255f44d489330fa21e341cf83a3152e2a242cb974932d6043c54799af14d565d62ab863932e96b865be9ac719d96b7e80f8fe103fa4022a37d46f346f0e8c545546fb46e51bad6cdac719d55616ab2874d2b0951be087839f07460e9cd6c9add35c228c41b88a9f0fa251bcd6f5ae186e2213c54f9add0fa228c4d6fca9b098e269c324940b153a51b44b65add8202526ad6cc371153e2a24d6d8a30b46f6b5c51483a3151668dc1d18a30b46f500c1d383a3153e0e8c1cf8371074e6b644de8a89153a68dcd6ddac7150d6b6607381330b3a0cec3e78a89153e4fec4d38899290a502c0a28335041e1fa2d6bc3a3152d6b5680f81b11fb96b4e332872eaabb1f04aae872eacf3083c0a24b5397022dec5a987d12cf16b460b2861712ad6b3e31e94f4ab9751f4ae556bdad7a05fad66d75d21e16b2e0e191a0ac87077cb2181e6b59316bca555ac782661f441a39a3eb58b213cd4e5ac389d256b2d60c4e1357f1b0425b5abd8c7253d2b6cc40709be1b04b6c9580ac5f0334b175abb836248f2ac7c7672b1d57563cc95d4b57300340c05ab7b46a1f12291c1010a4559863a9878f06265982d28c10134a16ad60879ab381024cfad58c0e72a39564608d87992b216abe1d6988eb55b5b7431159eba76267aad55c7990aa153ae3c887d129d6238c25d579383b65e4ab26c5af2c996aa60899aa785a60c2ad52c11302562c849ea4111822204aa325c7970c961f1ad51c39d27a96a8616b9724b53f0e8c1ea532b91a24caa7d2c7d51f4a) (q (ReplayFast.packedGroup 6 0x12cc67829b059247445c6d59d05d603640de8b8d34f5633ea929457319e484ac31d845205a40148138ff50412185c7ee85ff2f56217c7a88fc9004a618ca929457204a633e0d6915333765e12c31d84505360b2416b901d205e567417580d90e7206f4bbf938905116116c229863200a083481058638446083c8ea5845a056477c105924eafa764e4be9820123e95676c9c923ea907520c109821b040244baa41cfdb1fd607f480a4fdb840608547ed540d8426086c735534185725672945c4572ba143ee30099e2819f17442e986f08037005c00d80cea17f155ca414e6989c62ca258fc5690102503258ec5bb0a8213142c9495592aa42fc73490bb057243ea50aca15163a4a2a50acb1f142942fe4aa8e6905620ad485f43b1a6820ec2690c04f1a41247e8a9841f11f6247c8754d21848a021c690582f952e09cc5935827b05e4092bfadadf2fea44e41009124afeb084c10391d2afd3505cac157e581ce55a260cc38118315f3e01499fa80e300a403857918f9a6502a7bd7d529ed5db6011979082df16a40b7574b8fb6670ab98c11334ad44ee3d0913aadeb5f54cea51538be2454a589c79516255a4e18996928b9f16642e753cb8a124f2a54fcfa7153d1b563409a7e88bb117436a4fa785923e9ab50c2530ded5a66bf4801c933316ac4cc5665849a4e9c2ec97649323589c4c856298b5e6562b11c5552c51580e2ac9602ab7716d4c6e559b808e666a23cc5a508f1558628297f4a7b30404c8253cb8a8a609a6bec55933092c1e2d7998c91b71684b1140058f5217ac5838327000a35f446d53b18e2e3dacad65343acca06ac03093b0a63318840ed9aa32f3d499e0cf830ca35700d4af8519d8442081c8ef5195806a03ca8aedaa134bd450612d976ca2370b3407193769fcf4f6434543f78b560fda7cad26725013dce89f821b1fcd01fe7b9807f036a06b47ca83cf2106473c0fc85d30bb24c6288ad15f04363f827cac3d507463e1e67481f302724da27c0c6ff158d3dce03f81ad2f860e8cd2591ce9edb3e047b6934303a2073c7b94f6d9f023db48ca81d323553e067c38f81037206ec7ca4f819f0e3e040e0923c9f0f06dc0df81bd1f0d06d688a81b522ba06dc0df9140a22b4454d4881c30396467288ad1152226074488d41b5835e06d4d5d5185a8da46128e7d6af21065efc0f98017018e046284cc6872795420e006801b012e0462432c17b02f2174c4324fcd99d207cc09c815480ff420c84c8ce9012e5abc06397bf03f2174c8e785d900fe3f327eac7912e913f36c94836c80ff0f54426884f3496077c0f0807f0cd53f2e7e68fd505463f2a8e7d099012e07e434385d90ba6420cb578ce9018e5efc066968d26f6473c08795472632048c8be85810e6200d401d84a109f14c66087940322fa19c28e7d099012e07e42ef90832d5e33a406397bf25765a340879403024e14f441e83d510a6048c1b287ff007229b4255830d052545f62b490b180fa049284cd0830b7e05542c0858b0b2204e4b89826703e541968329319044245f2841c99307460f3c6748f99213242c48e78237210542c61198231216154c6a9891cb046e41faa98c233046242ba93fc21b24fe08cc1188fc0a4ff400411b8fb4a133468484c824524fd51b6a368215044254367fa902d048a3ee2a36d46d28ef467c93b8245212d51b61098fff046641aa8c2d455223e08cc8c25455a22645141229074a13f046cc604f638baa54c27a0c6ed34413cce376810f075e0334d1081590a96558271ac56b2b7138c62aa940894571d1c3a6852312d928860ae8a0c922b24544d496d893f70b3c168852493eb1d343c6950d12a523ce47996e293db13642cc852b0a62170cadd945493d707440e58f6293c3166422787cd2e95273e36087911039007600e89c28cd316acbe7416f86b666ca00ec01d02de276a2b6c6c125e9149e2708e3482df149c4eb89cf003a19a484f89f102de27cc2708f3282df13842ae89fb1282170cad685950ade15b4bf289ed1c6227844fa85bf0d82566ca3b89ab080e245c4f5816f0ac202cc0878157073e63324fdd4172d4227d4af989cdafca2782293c9cf13ae5a642ce855d09c2170c4a094172d42250ca05801d2dea273451585272aa63d0451049cdadea275c2ce89cf0aba5a6427085c31286502c324801d28da2734b7a89d70b3a273c334855d2d3213842e18943281668f44fd49cdadea275c4e7969909c2007419d859d0aba170c4a1940b0c922734a36cf4113ba25b43e7946c939b2774ad889ccadeb19a4b7a89cf13ae5a642ce855d09c2170c4a094172d42277ab51c56907ba0f7c22084430102633a718c5bd1c615a863e8959aad33427c4ec4e31abe638c2985c78d261556ae3e8838b13454c2e2ae87d130c5427e4eb909f0cd200744e697e513724c2c4ef97d5136a16742ae801107c2006c7a089dd12da56143a683712aa6551c4cf8581014e58a2985c01b002e2124ad5509fafca4c2c2b48669003a273c4da89b913ae04cc2df96990aba427c4ee85810f9e5fdcd04850112d95a66334884f2d31427e84f962d874e551a985c9cf0cd2119427c962d2d464c2aad5c3a72b56034cb5056f5abe63242985c3dd13ae272c26c83e526155a8e2ac8501109e2124d6c89b513ae04ccd04562d8cd200744b685652fca58b442788492fee) (ReplayFast.packedGroup 6 0x1064013806f809601ba12bc0410a0655542448eab312e0ff43088eb308321ea432241bd8a06100c75680410c221c24321864108321ea4aed8eb28367140c0d99761006600b47528e0b08063ab410a8e968367140c2fb85f31d4a3ab42018e0b04263a5a035c06b116a23742a1854503060c3405f8ea305e206c41e0832280d7150c2a28183061a02fc75182f10362140c03588c5114a06ccaa6818f1d561714bb08033004e3a94bab8df0836706c4281800100965d84c208df10bee3aacbab8ea481e3013c1218188817f0a6c14f99b11d3501ae75182f1036202fc035818a817f3a8c17881b10b9203c474d8289000e02fa078c5430a8a060c186997e81b7142414c40bf831201ae1178e9680a300d42828509011a64ba026c537311500960d98027056e5e9cbb0402187ce4ce42754003844e1cb4393872104ae000c010902b24ee49ac84b8087095a0094931804d00a25d1c8a183cf233a4dec24f880506d50146bd5937f1f1206b40ec80491f46467a026c087044e4b247c48049017a2224431804d22864dfc333938e809b4674125919f03665de2012c7210e4e1cb412b80030042425c9359277095a40ac1f1846f338a0094bd5914321564672012d02b24d611bc84b9277095a3e24582841f26be2bd2010c0030e421c9c3968257004249b484a9027041e08848ed913f04964decbd580f12336133c01280230096671492f8473160a01340d68fae809b29dc0de923a8043000c39087270e5a095c0108fb9041e0884842907504964decbd5907b1eb6009484999c51efa06f484740258bfe0092010c0030e421c9c39686fb004240b4107822123c245149bd85ff2f563e2c0359265004b4dfc02386671e9a1002010c227004a01347fa824b200a08247ee85ff2f5607649bf817d1ea24094010891e809b12b433c82270c5a0dc4107822108e2021c0288889110e2234412894f1212248c49f89a7135213b427585c10d9a171c48185b30b8a172c2e686150c261a842cd87cd017e2434498804d01b621840178023085502fe73d824b1d2901460438471095a02f405f80010092014402688af07b625944b5887f10b90f6e2dc84710cf21b342e385c50c26220c2e0891b123a0f6c43f894f014a1a842d481312ac61f344bc48838b72241c4d68882915f3934bd58df2910711c4ab186a112c6220c42ec921014a057427645c18b8213b2412c679110e22344a7893f0d9a171c2e286132ac61a82012c4ad0cf2185c7ab86cd12ce23ec69081ad35aa17fcbd5937f02fa3d44812802122a5000e39087270e5a095c11386fb115e092c42e80030432085401297471ee63ecc7f68fd9079e19e4256937b1eae133c6fc40258e5a1c842ff97ab104a03c48318ffd209606e4025995310be22dc7e88879004a01a2412d7ab0bfe1cb43938721104a3eec7da8f4b1f82217c0dc804b32a63ec49bd88b1116e009447c887922a601b47de84191ea5209639697ab0e4e1c8441290011eb206e49bd8a790cce01ac82e8f53a7163d369c78af78b56127a53cc72126fe671482e846d14ed2096bd585ff0cf220940d6937f02fa008453c81b9036e3d4a53ccf4d1ff6247e236891e904b12b439697ab0e421bec7ab8f4d1ff20f3c9bd84cf15ce29e4333866515ee2c5c7fb841f062e0c747fd8ac115564e2c08988249eaf185cbbc995d0d99000e830906b1ffe3efc256804f1eba5eac7ab81b932a622dc43c888b017a000c0344f5d8c2e013c7f581af2ef222dc45c888b127e02f457c80850cee07e242ec8af04961c84393872d04ae089c109821b042e2174ba3911d20f245e48bf83cf009e021c256937b017a133c44488632ef237e613a8ae690bb092c113872d0e4e1c842ff97ab10ba010c42f817d25da46d47ce92f5214606b40258ff32ef12176bd585ff0496089c39687270e4221740be8181035a37e40118f7500923d7498b91c51f5f2e34bbc4f75a0fe42bc02597849ebb008c14d80491eba4b4c8e5910925ea0b2403492ab2fb621c27aec049010e12b405e888910ea5db26fcc2271bf23ebc7ba8f5d010e013c2568fa39f6e5de242ec72d2f56092c11387270e42011cce2885d1bf23ebc7d18f5d08de12b4855cb0526f6133a42ec85d039e06e48d6485d808e008485590ad21fe4bb49849317238a021c02797791f4e0f640b288b12542036442e50ab9efa4c3c8e190ab32a6012c7f9c087095a3ede45b888b01793df620f846f14ee199c57a48af8e421c9c396825704c6520c31085ff2f5607649bf817d338a002c010804303520c04be988af0436080490992171efa11bc0e78a76915f618c0e788af1fe6080c7db901100d6403a7f9d01520b63efc81b816701120f6402480d926c922bea4198cf1fa5095e113825104ae22bca4185ff2f56487c7f998632f4a633c7e9901510be63760ff904eb19f0864101900b10be3f1ac31cf4f04063d5abd2c1b92f493fce7f982031ffd5e96012804b2f4a080cbc29016af4b012c012906b2f0b2e34ca9521f915e520cbd5821b04023df48c8921f0046012cca981b9171b5e9445b48afb08a618c815927724d6467c8ce91430bfe5eac42f8f8921ba012c5c6952528ae484c0d6841f2f0a22bccff4b8d80960094815919d2286611414d82c9171a48bac31d84530c6467410791e1224246248ed85ff2f56217c7bb90c5004a))))) (q (q (q (ReplayFast.packedGroup 6 0x8bccf68e2e8bdf06dc71b8f27077e0bc4078832511ba22d2276c5ef09da0b822f7d71d1d263a3c2e6c71d100658d2117c22f2f0113ae2a1854509d5172e0d385c980261bda2e0c201000e1a34b4685c909da0b8cb8e85c103c206d4109940d0b9638941188e468b97391c28385050a86151416688090c02394c18595750dae0bac64945c98402001c27682dc8b8f084c10b8e5a8b83141c282961e89db141c28485430a8a3e6414c84eb849e094c18644cf9cbe0884791443f8d0218043fd86b2805b00b40158e388857074472b43c58c1e07443d486ba850f1894436425783ae4f520c7c1b705d6062e30b818a80e73a1c74882d71c8d001e0038e4902c65eac0038e4900e610ac75982571d4a140c0c78287087d063e0038e491d2e0f147058605031d10fe0038e4902c600e40c0442b8a0e140c2a185370c120b5c3c387850ffe1f1a1e2c3c5000e39240b1803900e6699c75982571d4a3aac28185430a6e01ac71e8e9d0f8a143415d87a91ac90f160038e4902c600e40399a671d66095c7528503050f0b5471e850d12d9095e0038e4902c6182c755803900e6150c2a285372a4a05f4d3382c903ae3acc3e28e9d1d360c2c73c81bd8f520bac564418f84363ab205fc5070a120a5a039c0071c92063cc1582db1d660b3c74d87391d3a06f414d8e9f1d2e140c21581ad00e6095c2018ea50bea0d3405f80512f56075c7138eab1cf203d43d488b112a21d6205fc287085601cc74f834b000e39240c7982b1d3a0b6c75981bd1be20f1475583db0f5202fc5ea43c58b1215ec0038e49031e60ac16d83c510263acc0de850304ae100c75285f507b210ac1678e9b0e7205a474e8e970a8615140ec945300661c9c73c8eaf05d6185c06d8ac711621c1c49b8ea70cee10e6247973c878b001c724818f30560b6c75981bd0a06095c2018ea50bea0f642158173059e3a6c39c81691d3a3a5c1e287a91d563ad40ec80330e4e39e475786b30c2e036c33b93a4878b0a1c21580731d3e0d2c1a68c02850f3a7c2158073069a001c724818f30560b6c75981bd0a06095c2018ea50bea0f641678e9b0e7205a414d85070a0a150c29b87a70f8a1fb43ac81d9006619dc4bd8e791d5e185c49d42579d3e095c74b407380e6001c724818f30560b6c75982cf1d361ce474e858905363a5c2a185450af60f14bd581d928a637c473c82eb050e35ec4648817116a00cc06d8eae878b06b474f8e97000e39240c7982b1d3a0f1416d8eb3059e3a6c39c829b1d5617ac3d487590f92237c1944073800e39240c7982b1d3a0b6c7598e9f0a8614dc1b180731d561f143d48bb680e7001c724818f30560b6c75981bd0a063a7c3f08ead08063a942fa83d90c0a5ca475a87df059e3a6c39c81691d3a0a6c0ec80330e4e39e475786b3050e185c33b80728857001c72481bd1d3e3a5cb94825687fb151429b81d7025106f674b8e9f042e382a0c7c5070a120a5c0c780071c92150c2a2830b037a37c4144c03903ae05e20c7c18f0512382a1edc5030a8214dc2238449091256fa144ce971d3e001c72496c504af0864756418f8a0e142414b8e9b1d3e001c72481bd1be200e40bc81d71cf23a74175829d1d3e063c71e8143170506f603381638a8a14dc09540f58c2267b206dc23332a500ce30d8032800f001c74e40bf8a0606f2037c4232f9d001e0038e9f04223a5a019c5070a0a17e4b0b40079d2e036c2a2853702563a5c0038e790a0a01641e581c3017e01bc2838503042a3ab42018ea5006617dc0b188a9114e237446182570c42076c2fc80f5034e179421f82270d023a9c13e87071d5d095e74b83cb1d5660ac19482d90f523aca07ac62103b65e7c2fc867105ce03d20dec4190846109475297bd1d4d06ce024806c817f02fcc1541898f52329206dc2131c1502fe28185450a6e14240828037025501be283829b056e0a7c71e98b31d3501ae01e8ce6804b202487d40078306001c14d93cb017d001e0d88503036622ac43c80070bee17cc2f78ea51d5a3aac20197571c1637c40168256800f001c1758e9b0a0e0b9c06d4007800e382c0d98025114a4e8c03581b1030605ac0de828900de37c4025977f0312185c75783db1c4e08c474b43db8b16077c1ed949709821c8c37a95b314dd0f6e6f88ea50a8214dc7538443083e29d2037ce9707b60624027806e87b708c40374289844e062c0c48617009e3abc12e8e26837b3aac308954d2efe013c6f8806f80a2389a003c1b3004a3a9401988a91126229446293a300d606c4037821d000d063e01b8ce6800f3a7c0038eb3037a3a6c0c78e3d027a03ba0c7c03705b2339a07ac7a7064d001e74f81830a86151407a8e3d05120c2c74d82eb34fa001c0c781890c2e089c7578eb5079e25fa144c5070a120b2c14b40f5827a143407a41bd8a0e1424166829680df06cc0128ea5006622ac43c81b104ae37c2012c8ab10f206f47058025115a24f40d8850300de0a246f89757087255dc75595db090e18447598ead0f5219043858e96851300b40d88257809601a2037c1bd1c1600b40d8806f004b00ec0228df11c7a012c012406f9d4e22b449e88ab10f2161c281857b00de3aac3088257083257441fe42578c861c3c74b406f8a065d5cb378df1083201ba0dec8ad127a22ac43c81b10a06010412b8ea7037a3aacbab966f1be2) (ReplayFast.packedGroup 6 0x1644aa3888790564af2441c3bb1f85218e1e283550fa60eec1b487d910c6220c443888d0d760a4ca158ba302be2d02446d83507760f141aa87d306d21f6441588330bde0a4c446815f25320a045a0488d86aa2e8c444c2812531221e5a1815f1765220e4318a370fb21644ad9829310c60f141aa87d307760da4aa385912b6620ac94c82811469218e441814710c6219a441c16102b6218c62c486d8b7a5f342f7486782c22b62431c3c50fa60eec1b4859110c6551c0b087d90b2256cc149835510564a642c895b31ad5218e1e287d307760da40b089fd10c61aec41588330bdd218e1aa87d905263114a15828110564a62430c565277d21762d48133294a554a412c3710fa60eec1b4981e90333ea48dd47c98b22551a3c0c8b30c121e023c3c0431a691aee3ec856b0b8f044c9f698b3024d0f161e285c70d751c8e419882925c91aee3e986ba8d9b465c12292508d7705840ad8c888ce31814b64464dacea105a320d9450d6d171e1e285c70fa605846d645c7878a05841e287d90b2256cc14987d30b8e0eec1b486410502363a320c5912b661f4c3208d8e8c8f20ac0a946418fb61f4c3e5830f06e651ac94788e510660ebc46a929505f2347430ac245047a426cb0e91e8878b1f4c2e383bb06d21f645dc861505262e9c18783c48c2b677c3e9991d169d17be3ec87db0b1216f4089856b29da6a4cd1287ed2cea4dba2e6c1c12499171e19e990e8a0b0d6c1a18b8488970c6ca59442b8362393a1fec30f06860f161409282870b004c7c741c784a233a20c5c7cf026624d419a40f181e21c043868f3481e33cfc3838f3080e70934674402d8466062a015c02b005a01cc0788201000e084ca0685c71cde1a1c0e385f905ee0ff473183850c9e0f121fec2f70c42391c28197571bde036c0258b8c870b0bdc2fc868701420f8c2158385078b112c35943858b0e15042bd87290c9a132c732849b1996331c26e8cc0838f0804003802b281a1a1c07882131cde38e42e380730a0e14142a08543038e0f142f2862b2cca0e14712823714d50f16109802b0402001c0788073281a071c1e28e631cde399c3828e390a061804738850d19aa1aac66480a316bd0e161e28e631cde399c38286870b12161c28385050a0615042a196650496134c712883d070a17943008e710a1a335466684ad0bde39921c2c5452cca162c12581591cbe389434385d1033e0ff42568e650b9a0e1435985ef8e5639d21c2c3650d5a0e1465e45cd8d0e1ae4225c8031ce90f163438e6f0b1616242c385070a0a140c2a085430a8a180c2f2862b2cca134c7128237078a067c125883d1cbe05641fe84ad1cca121c7bc93b287fb32a4668839718150f16b328e250a064e4c64b9963095a121c73241c78056080400381c728190c960278866838f0c9434385070a0a071c69182e2864b141c28498872c320a620e3c1e1032a621a015c0f10402001c2a08543064a0f1401581c709da0ff4315402b88960f14192807301e2080400385410a86085c0e3937f1c863c4c785860509da3c14015870502fa18ac01c96651bee191c716444b878a0804003844b2756071a225c3c5038e05cc3d383c50a0e140c225877f0ff6085c78d444b878a0c9410b8f0b1dda1ea478b43c5864a03c410080070a82150c16b821b078a112c34384ed0bde4eaa225c5cd1e710f1610d8537064a0b5c2a187c50402001c0398503078a4dfc66b93ab1c8a3d0c2868f2a878b086c16b85070402001ccf7832500e603c414d86151e72391479f8ee31e863be406c87390bd60f144ac895d2746231443c987908960b9c7478f9303ae38ccbb68e008c2b0c942a18201000e03c42a0868709da17be315819503e917367a187a91df10c96bd59830831f08cc0c741c7842e17ca0b5c2eb158d01ce03981b704363be403981b9035e06dc0d68e572e5637d2039c1c7035a080400385071c760c940b5821704364dfc74380731d1e3a2ccf786870c0a3a0440c8e82864b071c72381c31d05071e1008007064a071c310940d05ef141c28282f68857119423784731cca39ac39486871f09071e19281c70856399a0e3c1c3038e3bd2192c1ad0402001c19284ed042e173412b8059049606a42f785f384363c3a2f7c5070a861514cf783088b9b0804003832509da173410d8e008b9b0804003832509da073c10d8ef88b83161c281857b2b7e4e2c21b849e89db141c28286870c0a1792192c621064a073c0e98ef4864b18841928dfd03a237d2192c5d1035a5ea217bc68729b108be0dd80f481e308bc07882131cad08be10080070d1a1734078829b0a0e390477a822f1dde085c77699ef05ae5a34b8e8edb1dfa38ac74180d905ee06ec07a938930f108be100822f000d03c6100800701e208be1298f9881e3080400385c10436085c283850501e20b5c3048f0f1f321b5c21f8f1a81e30804003868d0b821734b46821b042e0a6c2a1853709da1f140db832501e208ba2e6c5070a0a186c2ff85e481e30c9428385ef0b9a3c3c7198e451e8667bc0788ee31162036446398788b9b17cc3d48f170b9a3d1a2f9c0331e16173479d45ef9e4a3c8c3d480331e3d08be2a1854503060c3414d85ef045e09e41df8ac70e3a3c8a192c50705d60bc478199ef1dc108be2a1854503060c340db829b0a0e1414656832502e623642f293a30c1a)) (q (ReplayFast.packedGroup 6 0x31a2412c8252a8d1f9e6b88338878b056c1e2812d0fce0ce43e983691b2e34bc6cd83610b220574627888d2b660c4c6bb47e7825a0ce40ad83c51a5e0d8450588a71b321f4c1b487d90fb6164442289611b2e057462795470ad6676ca769435021e20cc65897991aee33ec0a881852c3a46dc8c6822d232d0f1645383390b220f146d4815d2c5a316a344c563115d0f1656c812d067222a434483c511560d842d485910f961d3c3f3962d0aca171c45248ab82ba22aa00dc3df003a006c36f84d2878b0ce40ae83c48d1322a419c812d02ba22b21e2c3c50fb227e434448ad8b221f2c718962d18ad22ae2c8962d18b922a619c85911151229e0ad88a7115634bc4568d55185122b619c88ab02ba34da455c15b067222b44558339115a2884456833902ba229c3ec87db2ff615ac37585c70fda5ecc67e8d7919660c44a7c48ad914e056c4568d971aaa3162457c5fd0ee21efa456c12d06720d8409688a7067216a43e588ad115e27e4bf897fb0e8e19443f3993118a122be6aa88a6915b056c56748a7825a0ce42d4815b0b221f2c4538d9b1a5e1d3c1b087e7133624cc4558c4f1b2e1574ca395b31aed22ae0ae8d96914f0ce42c888a7115334dcb16815d1851229e096833915b21f643e985910afe58b4453899f114a24ac1d093ed3166218474294cb2e4d229e1b085a90f961f9c3a78e84914b266c4998e850aba651c449c15d18750ce619c8a3691131d3c2cd863928c64b44882894305665902443c1db0ce51a264b097fa86731a2409687d90b221f2c5198339052658b444389cd112622244528b41174a2b1c09a99a3132a23844538b6d071a611a453c8490fa60e9469948a5ad26291a449c8470ad65fec3ec87db0dd61fb44b08b7b16c6468c56348878b221a24b1687d906720a4c519812d0fb61f2c44388932fe25fec2b5884735c21d1c1b883a5114a27bc5d18b790fda468c5b048a58692166cb61899f1292518c45298d313ca6a4c5ce48a5826a286cd498b4691270d244448a3505025a4c5a6813507120ccc470899526b922265fb99171691221e414883307aa1a2219cc68907421e84519812d0fb216341ea81130b8e1aec41483090a76154c2b485653166048c0338339110e2fdc5f68bd111b6266ca2e84d509be132c5f248878b36221c54885c317e2250ca0599a2910f135427484e109962f3a19cc68907421e84089830904fe171c2b285690a760f5442488290d761644ad982e7025a28cc1a487d30b1a2d2c5fa8bef1ae62f4c09a859b152257e426a84dd071a132c19c47c9b306170a391d40b30b9171e3ec83a10b8d1a26096815b0b222eac5c38723178e1f24415888717365ab434448878f92221c41593ec910f1f642c882932b663f0a3e4c15b170e04b43918bc70e9e2eac1a487d306d21f642bf87c9316621843c192fe8f93056c5c38bab0fa604b43e4828117364fb41d68fc28f932e1c5d5834906d24a62391c15b13d21c8c3e485ef8f2a1f643e985bd0526673444385ee8f931c8c0ad8b87025a2eac1a487d306d2222441993ed0f912226391815b170e04b45d5834913d21f4c1b485ef0f9322245cd472382b62e1c0968bab0fa60da42c8882b0e461f6435d82928e474fb45cd96950d13551c5a243c5908e0e9c3e98d3286732f9c5d098ef16e90be6ca488a4825b1f4c09689f31772056c5e483c50fb21f6c2c887cb2c5a2d3c17c837110560e8441983a505262e9c5bf833918065fec2b587ed23462d9a19cc281026a235c994955b11a60ceca428339048208ac06842f982b61f4c0968bc905f20f52323c7d9340a5fec589868885f304b43e9815b179264cc17c442d85020c4c94242f98fa604b40ad8bc917f2211c601855d10922ffc2c8962d169e2ee41e287d90f9615fcaad8ba702264fb4c59886117e6165c3a98127024615a40338bd70c7213a46ac94630a6210b44a2412d8b22224cb168893021e164432383c502b61f4c6ce834706d2224c08787230fb21f6c3e585890b7a6abc1498d8305024a543e4837110620ebc0968d090c2a23948d288d510c60be42b583131ba11f263e4889391261f4c595489382ba224a452c72f0bfb17f42fd943a91271f4c53348878b2215fc2b193e70f8e186c4c5472390661c8c41483d48e4720cc0ad87d30b221c8caa38c6a8e47056c3e9815d1b910f163e985910e460f14aa38c36878b1f4c1e28b948e471f4c5ca815b1a860e9c61b87d3078b05746b7415b8fa60f140ad8b9502c235ba0adc591110e056c415954682b71f4c1dd8369078a1414449815b110e1c8c452816116d522964438591075e551a391cceb1a6e34a41d7837325c9056e44983c50a0a1f4c1dd8369114e056c2c89547021e229439182270fb6164445548a78fa60eec1b483c50a0a224c4528723044e1f6c2c88b8f114e043c45488ab90564bf40a8961d241208b492a48a9878a2e3c3e488a782be2cfa452c37506f6349a449c5912b66221e1e288872f122cfa443c3c502b705840ad8c3090db1aec419886c90c718a49a1482590564bfa1e2c825078a0d543e983bb06d2218c18e88872565218e3e983bb06d20f1441288631106224c3ec85912b660a4c5db83fd1749224e3ec85912b660a4c1aa87db0f960584449954710660ebc68d8dab1b1a5c04187946b252a1854d43489386aa0c74443981e911b) (q (ReplayFast.packedGroup 6 0x80489a4c9784363aea64ad1152271324e10d915e8587443c16182b905764302161d0f50586458a641c5d30baa3206aa481f898ff07ac1c7970e98df086c8ba4c6bb2960982634c5ff10bd30c661892388ed71d7c3b5866533cd317662e917503fa483262ec2032d6d315e98182032415313e30493a0816302c40f94c3da4724afc10a9158986b0e3c1c88b3c98634974151922a985f5c6c8fc81fd040608048b192d72d8a4112614c1d928ad306601c8178981f1d04605c56b28b5300e14982910bbe00640fc4bf3841243725f8d7dd23a52fbe86690c5042a42ca5c7d057042a3f925c6d717042a084c8374b678ba255fa5afc78f1ab12a4631093d515212d3e1d09730960b049c086969c9523044caa293530ce529e63d0811b061a69648a0815694ef040409140d580ae035406981392a8d1cee3ec873b1079290631493d49447336c31c8cc49443330c66c4a1b80325cda505c04334952826adc81230aca04124ffd8bb1a8a1f024fec5db1f4127de02198b30baa05fa4f9d2b322ca27cc15c82b725c60b4c87b49f3a566459414f928e93cb04ccafc49cdad5e046c0ab909f35364e9a4c5c98b192632541c58c9c9317262c1c78387195d262e6538395196920de3ca812d106d25fe2c6883309a525ee9fd834f148125e6087944b2a8d25be189951092cb2594526496ba90a68c24b0c56512c125964b28a2e92cf558c4d3940b152925960ae8a7c92c768cc34d88e1132a1faa4b0c2e122ba0b8a4a8c5ab2bed12ee26584cd0d7a02cc99e84ba8e830a4c4c0874133e124f63a685ce926f139ca964935a852229a491c59b3379247eb838122923b0dfcb34491b9326551a46fc96f0e21235ea41914323be081c81548d3adba05e2466d7f52dde5672464d03b22aa081c8f748c7918e0d4c19e8bb6918f2e4c1a08d38918b47cc95f820f207d230e14f82a3230d0e4ec2481f483974cecc554005839600121c0c3811832230c1c38393189d230ecd38c3c916b22d44619129041e3f92461c2210412403245ad05722ea081c90648afa64a4f4a231c46302b122b635784a0915722ac4569233053e451a456c2b9054644da455d24322720ab491348a98b5a6382453c5670f2a2114a9c48a584de0f32444c11b0752573a443c7ed0f8121b62b594f090c717c401783e690c3025c06947e78ba25e8a3e5c5af093d1e0601193de8efb158c2a846eb8b5e126a35dc01d0de65afc377468983b24502328c60510bd191e3be94408c2b1f643ed94312d8d17be47083368b8f0db41e843c58fb21f6ca1396c6867357c400596c0858f0c441408387030a521a096c12d02b621243e999e4825b15fc0ad8339025a0f141a781330b521f643ed87d30f961aec32885ef0c2a211cbf897fb0ad61d1c2e382930d121f9c1638a090c8e1fb4375837119561e0467a97b32bf209c4ac39a2f053e4522344c56b2ff6211c2c8962d0fb21f6c4fe8c450fda1bac60691a3183d0b1e1a781330b520a041c4833311ca239c47088cd11362654163814504421faa30ac12d06720f140ad86bb0ca217bc2bf85912c5a1f643e987cb0c2a171c149868910c2039c1a781330b52218cb808d8d190e0e2419988e1132a64da431c5a90e9e528c4cd88cd10c63114189940690c75ab456246898f061a243ab80ed2a3a0d3cb80836d252d18562c8962d0f96154c2b2861528121a266f18d8b18fd18562b285530a7e14f41a781330b520e84184827f2812378c63f874f294657e44cd838d12663454c2686148bdf1644b1687cb0bde1a242e385530aca50246f045ef94461f643ed88472ff615ac43687ed0dd617bc5638cd923463462328c6bb0b22056cb1683c5067204b43ec87db02ba19444ff88631916211cbfd856b10da1fb437585ef158e303c8d18c2090c705742c8962d0f965a4c2ae8ac72812171c2b28c808ca304b419c83c502b61aec0ae85912c5a1f643e987cb1c62194443187a10742044c2e39a95061215a42b298b30f0631bc6418123110e2222431ca532d262992328c12d06720f140ad86bb02ba1644b1685a90f96211cbf897fb0ad61d1c2e39553132a267c470894928c61944bfe946a8ca327dc3288c3e8fcf039c0918d6d1a8a458c15091548d7704b419c83c502b61aec3f38aae9053139c9a795b08fcf211c41485912c5a16a42c6815d186630d42ae87e728c6170c61684d509c257b461747e79a9e30ca35dc6bb07aa056a35dc12d06720f140ad85912c5a0d3c3ed87d310560e9435d815d18260db40fa98648d7704b419c83c502b620ac1d2834f0fb61f4c1b681f52e1a4822344cdeb158e5ab46424615ad62334a0adc12d078a056c3ec87d306d21f9c344861505ce0a4c41596950b22551c52b46158c2a1a24415833902b61aec2c88d8102ba551c61e46898fce185419c812d02b6218c4368d810d12057461e468990da281c2b587950fb21f6c3e585890afe16f40878e311afe1a24a7185e490c71f9c3e98369067204b41e2834f0fb20b9c140883185264a623c0d8bb0f0120960cc830c8c2b20942bf87d30fb22184c5985650fce0da419c812d078a056c7e1834f0fb616442c485bd021e56ccaa38151105620cc41883af10c6587430a8aef2d26688c67946159b02341414092950c2a4692412c7d306d20ce409683c5069e056c2c88d410f0620947e1488d82ba) (ReplayFast.packedGroup 6 0x322a196d70915b105d62168803108621341e7884f0ffe20141b28175065a3f344be88cd1416029caf8808f02a9282eb5788d70302175c08c8a0b020a043caa385651a8d233659d88cd141734e4691813d1a4d25f67e696af05220a5ca10811b213e6a6c4e685d50bc627f409c8157032e034c4be8a0b0086247a505c8d7015a00d4b12866b03cd0cb61e796af0fe6200c42787ff100a0d941968291052e427cb4285d50bc6064403995cd02f6235c504c03d006a048a196d6af065a233450584aa919b2cec021804511ae4dec2508adb15a65c8c34e904126823faa196c5bf239e0cb446b84ab00d64f42196d6af0302175c144d5cd023105d61e7842d1006210c426884f0ffe20141b296a7065a0f3c7e681332d5e16fc3f98803109a213c40283650676233463f89bd1512043caa3909f139a4f942c58175123e4f4446b417598520a245048175193d233654c84b7165d0cb646696a72d5e2df4563909f2d0a01cc0c8832d30ae2cba5bed6a72d5e2df408d909f2d0a01cc02e80b3019a00744be8a0b230267649a6896d0ea62c5c57f84df357d2df6b57829116fa282eb4f80cd003a282cae64b7d915612ac13b80e714de2b240879a89335e25b4cb98abc919b5a9c5628b290236055cb57909f00ba508409c813306761e341f888cd032234644de897d33b24d3448f8d0b1a2a039c31c85a316ef1d4cb0148cd8236055cb57909f00e60cb418f8a7c865b5f7c66d88cd19960cb2216c42d14852d065f8913891c704d41c888e2967700f401f84aa865b0cb489c82970baa4e8248ac1eb167510b6401884d079e213c3ff8365067610b448a8fcd021e551c0ab8b41176e2ff463f8b7c968304bc3c68b41176a0fc45bd4b418f1a04bc5d883f1137a351c2b2856916ee2d045b94bb193ce351c2b2856917622eb45a0c5970ea6356259dc38f23ad245648a8a4706260c7c51a8de7145d24565238a370aba089c087891b2d3e04bc06688e3003a0e2c6a3856909fa29143c692c70c5a19cc3d88de712662e7448a8ba0885b200c421884d079e213c3ff8365085a2edc5da8b4316762d046f783971732379c6188b589be305b413b91389bdf4b0c3a98bb1187a366e2b28d6496830c4c18f8b991bce2d6259dcbb516de09b43618399345e497492d82b90576033c89e885f21b110b619d87d11b362d345a5878d167637bc2b8842d2ca6379c5a38c352e9110b65a0838b062610b49b88c3c9bdf1e341f88b3d11c60e2c5a08de78226504c0c898c1061a037ca954b3b9676378e18f8c3182da09dc466913891c71f4461888e32af9366e3e88135072230c4a4289a730be291a618c335066609fc6184d09900621341e787ff06ca0cec6bb81530fa232a45c98b3f30be0e444d39485066a07a462e8d211a121ea462b97ab18d2048a654c15306ca366a62bcc5724ad317662e8ca89bc3164c6e8cca71ac1366e5578d8f82ba29426c5c84f07a934ae0998d298f220fc2177c03523563f120a9d5f31aee0d9419d810f02a62134a018e3501ce35b4695837113260e8c1cf81eb19da2adc3e882ef226a47946948b83042604cc2ce9261347134b6a7e88d7a906235a695c84d07a9054eaf98d7706ca0cec0a98993073e0bbc6968b831a56360e09984b78f1a0fc2177c99303d60f3c08783a319da47e41cf8371067612dc87991ef05de2adc5198d7f82660fc2676c1f319d22aa604d8150896f07ac8fc919305d60bd41979485134e58cc55b415386ca26fc0a943f18fa207ac1c799652c65054e1b28aaf1afe043c0a9858f02ae5abcaf98d7706ca2adc25b82e727f626b44a48ced150e0334ae68aab09ba13642708aa715522ac41f88b0699db56b46c18b6b19da16742ae85c29b07043c0a985812d5e6a244b644b786ca57cc6bf8ab706ca360c08781570166054c2c096af1b160334ae68aab269a25b425b83d50d82213c5584d8b86ca2a1a6c1c10f02ae2a1c0668aab09ba2a84cec8aa69aff043c1b28d772be64f9411381f303d635fc4278ab7071e475c1368ab09aff48441c78ab69aef0d945514d7384da59f26b6c0392f56188c3e04d658b5a5494d568d5a9a9f16b42924d418436474269ccd39219247dc15791e69a7334e486782a123d934e615d82a3218d34d6862821b1f8d34ce8f1901904364882693c1e919b60a8481b82032039348e6918201041e4372691cfc904063f4a690d23904060804b8f4d09a4ba08046844d1d90be1754c594d09a4ba416410196c5260933ee0fa81f30ba66ae2679cc831f4e060266dd7d32b392336b7793a910ca2332618cc310406336a675daad2875336e94d92bf05464c12466d7d3119933660fe82032305335e0fe8213203533568a491e5040e40c246bc8d719a7334c1108de699a73f74104900499a33344671838b19c133461c783951a4d32a6654913c99975f7c6654ccd9fde08048994ccba24a080c8af4cc997de080c85e4cc1994e12aa65accb51982381a662c2152eba6244d664cc3842a40dc14f90409983330410a8ee5053e3bea660cebd053e3ae265ad7b5196a39b410d8e50996b0a7c1108ee499631f54aa492ba995f0e645b74cad8c5259d40da42ab995a32bc86a82ab244d32be15b829f21a532b689c975f216932ae00c800f014d2e3e5c790229953496410491d6994f0034b7d4ca58546394a64ecff12292)))) (q (q (ReplayFast.packedGroup 6 0x162c6f6465d8f2a043c1d6830d346e15ac0cc865d2b4e1f6cba294488cbb15acd1b8e810c9a0eb49f6828d0f2a043c18685bd0cba1dcc16682d32c1a63fc75f99ea8cbb1e549f6856b1d324ef4165805f1d7e37b2326c3ad27da0a343ca810f061a68dc2b58f33033a067c32e95a70c9a1dcca24465d8f2a16f4373825b286250bc0ac87c50b161974cf5464d8f2a20f4a7285890b7a1f146d4864c9ddf0d041ad8dac92bf09ec53e48cb8b160542296c28112be233c465852d0a564caa772d0e3286e48d26d4c7950ace5e343e24d9f9b3e36a46cf8da11b3e137c6d24247848e0bac197453f8a7e055a6b7c35306b635ba770d6090192007a48bc44f09b6169c36185b70266568c3e889169d831f4c42d4ebd89b66b6c36295bb13291a4e0f986929d731e741844eb58c765342759d7cd12f125ae4b589a68e47617c39189a69d5f4ff4ad148bda7fa617a45dc63b1c790896051834b0d3a07ac1368225117622f447089112bce397a48bc9a7135624c448b98da897316dc22786c91bae269c25c89aa8d631e54baa86b089f7614427d4ead825a555a755c99312f118761b285af0ede601c357861c92c71f3c4b14ea7abe25742752c4f12c9a3d842c6479b889a1f2a1e2c3c50f350e4e1c991e49d4703340ab4ea189be666274fc1330b5223a259dd9e92b852b5e1ce8ad68f936924ad143498b361f3c1a487c882eb044c2b595450f32507442697670f860b4c59d81749d3b054c1ea464b90a2192a74dc39f34b53a662b587c502525e4c18647d7afaa1f5a74bd6af2b9a055a737c38703d65c3a50fc56b2fae39ba325d4ed0cca15ac3258a1e9d2b0e3c3e89a47098d3a4e1369a2e91d364dc4749a329d170e1c3bcd5a30fa2691a3b3c18504e2465a1d8d4c70ece1de43e985bd2faa1ab42d794f70f36509c2a1947907621164ce98593027207ca72fc38734711f5e4258ad30fae15ac72f83672979362e1ce8d8a9d0b21445904e83825a5702740c3ad0f424e64087815912d2162c03d80fd29aa37b273dc65b307e509ccf04e79821e4f94d304e75835e06d2737c3a10ad6211cb1088369ccf1a94d084e65841249ea731c4f5010268ea72fc5af1ca71dbca2c4e4d8bfe18243e24e4989ea63b2723c269063248da32cc4f50cb1350e3ca883c9a772114aa0883699bf1d3cb254a239446337a282cd430a0a2e541a08d3a9a8734bc6a1834f170d391686a9243055e489a720ca1b2dd938f63c78d5e9bdf37bc71e82110426414a71ed73924a537be8b89147042e3fba6f1d12b1bde08146f14def9bde45a271dce3b1c6608549a04e3b853e0a8cb8c4e3981224f4a717ce2f251a455415c92b09c6f38e472982af1ce138ce7ef913704364542717c8c322c60ab496c4e2bade65bc2666d7f511560a7c1518ccc9c4f41b415790369c4b06ec07ac231273603d270dc04b0c225aaa706c2590e69382e9028237210d027e2be8581013d381e8ee902904164932700d249204a082c8ec4dfd8402085c9004df59bea482410b901a9beb08040ff905483871b5c13041af9bea070cbcf8df9248a06bc8d74df983626b2a6fad1632292073c0db8f692f3e447a6f9c1c322c645240e78f68838737cc7cb81c31f1937ce0e4960e9bdf44ac0ff913e9bc747fc0fe924a9b8761ec6e198e924a9370eb3681ff229135de1ef83e109960072693d1271a4e35dc0ff8219225d35de8a1820d2241349e8939687043e370a690cd211a4e407c10c90409a4f088c10b923e9a4348dc81e821b2571346604894809a2b5a34371938d099934263ea85e49997167c85f4cc99992455c8f881fd246d332666491d304224492664c20503fe44e23eac5ad0faa1d944094cb3a222444c0ff9116995332a48c681fd232d32a610882052311327e64f973b0422085c7f84c9fa0aa45cc10992548daf1b8c00e86d698ff16d4c0b4c3dad0230f48298201240d30f610b81ff203116362c686db2a0130e661c8ec11c22082c74c4c3998723a8410b8e0c987308040ff8e1a986361146188c390402637261ccc312406085c80a4c318432086c101900a9843332485a4bf1846246325d8c503349d0a3e3ce801f051e1d125bed1e5042a488a5bbd13519b2452244ec0ed113a532a5a0cccb16812cee98c830a95a715ac32593ef335667c2505c12119ce5fba1c9d8492df251d40e38393310e3e64bdd81f319f6176400981ab230924b665483651465238e00a800b02092016d4695d88fe700e4b3341758ad6516c089941d05a62b5a0a9c1751086292c0a9815d02ea210c596442d81225efa0a9c175108621341e7884f02a629a45258b37085a2cb225bc0ed0b4624b4a65442d9666277c08781572a8e351c2b2856912da2c0c0769972865b489c8a582152511054e0ba884306ca054c61c417586ca05d46bb81531a1204d40998b3e82eb1fcc401884d079e213c3ff880506ca10b425b8175065a0574594432d8676238c1968a0b072e0c4c61e92bf1a423bc47779a2f23e65c4c38092c0941705746bc8de71bc632ca196c15d1b5105d60ba884f14c612dc0ba842d109a0f3c1b2832d2d4e29945058de714a5282e6f18a4c92fb13a46af48cd81da2dda25bc175085a200c42683cf109e1ffc196833b096e05744718deb119a346a25bc133067612dc52788cd871e31fc13686c31f32496a25bcc21096e) (q (ReplayFast.packedGroup 6 0x19aa73dda5900be055a63fc417002604ea57bd9eb354d1efe0b087be93cb044c1d48e968c8f191c2f247bf82522ca2208c5bb0f46104230ac45b27c60fb427a80f92cb512e62eb85e318fd11fe1d68e7a87fb512441e41039082543a07dc10301f657321a9c7d30b5a22a4c90944082df1854a3f412987fa04a41dd8fc30ad605842df810f12da140c4f2847f13ae2a5c1c18ad902661f441a98ac50f325074aa28551353203fc07c89a5080a3bd478f801f0b522c5409c8dd702a2269c05996c10132502c25c956d02de2c2426a869515ed0d4e3e88133070605843b88aaf06a668fa23fc7710a0616fc2b58161165a275c3ca864d1d061efc79286df0db211fa792c8450cae511a4f2c77102c2279455789d715b25a9c562941d1ddf35acb4249e5a86a2cb232bc8450f2a195c3ba8761284e3a0a1fec12907f9245e5638ab116665a9c56d43fd877625b47e185030ad605842df810f07fa27943cc97cd283a55142a880ff01f24c9c2028f1f1e62007c58a8a971e8e2c9c56c8139358e1f440a889a7122e02cc7928b092ada3bd4ce884df15f527961fe87711ddd0ff62df85030ad605841fe87992f9a5074aa280ff01f24c9c596801f027256ca1fec10f0ee205841dd8b2d158a2abca128953286e2b6477a836907f9065e09699c0823b04740cb830a92e316a44f247bf8f2a211474188a70cae6a023b8c56b0eea0404d2897eb024654ac79546578ac61dc432b87be90df1dd47ac43f781fe0fda388c6c5323515ce388886f12e215cca264f59a9923d62798c10f0f320ea4798830c9eb31dd408097eb34a24f1c96487c09ea71b7cae04ef38ac61dd40808ef32fd53cae96487c49de76944ba04d6b81f203fcae649ed8f32158cbd645298d9227b42944991899a00724a9c5630eda53823ebc79927d11de69c386b28b6b505cab1435b8b6a578a094c1611652220c3bc81290fae0d6a467c37f06f235e23ebc99112a6212c087856b0b7e142c1dd8f531ad61f5c3cc8c0b3302575c3a395fb02c2168c557834116122bec53e80ed0aae0f9418d88cf1de609fc79d4d6b87763cac3a083b302c235ac5628aaf061e4a127a9c99112a6212c087856b0b7e3bbc3cc83a918166604184830d26ee02fccf580cd266d3bbe0b08f4298ff1b5c1f096390039297e0518b08932305845964953909615aca79895302c23d6a4a9c56b0ede043c0b09971284a03f44eb8f2728b10d6e094895302c22cac5968ad906f20d6c557495382c22cac7a98ad90fa204cc52f8f471dde043c2b585bf0ef204a42d1850b32e25094adc80e701fa3d6c3cc97cd152e3c7c58a8dd7134e2264a058c7f028a254c4c88b0901421d1c3038f589e3f043c2df96091dc23c7c00f4f5b821e509407e856b2b7265c41dd83b302ae4f9402b89d7003d297e7a981611dea16fc52f87cd1dde043c2d18ad902660de4a1280e7158a4fec4d38899290a502c0a28335041e05ba52fca5f01fa50727acc7990ad6671c6054f5382c204a45964f4d80761cac2504f4b937a007a7a3c38306f233f23bcc1610ef22c9a433c38304e6219a7a1caaf158a5a9c56c4867a8460c3ca81477982c2219c0948b2d152e0e0c3bc8ad89e7f039ca124f3b9df60c2a79cc5af2bd1219e4338161164d297e08787992f9a3cd2433c12910ce058428583bb1f862b645578b2d2d4e2b1452f81371de10d061a083531a6d219e79c834110cd3ce62b5812907760584cb88b2d1f862b644eb810f2b720de4a1280fd1d2e57341d48151158a04e4477801f00ea29f279ac3a906120c341458f31833a698a795c37f06f22ae2793c5812b9a0542792d54502261e641bc9485281668c44a9827f0e8e3c8e18587c51523076c5484f1f91962692781d363003d3bee2a88629344d3bd60b08b2a91df23bcd6b4ef1875268321adc35b0b461d5c9ff96369d83597c2894129825205845944c8b82ba322a409c5af0fa65ccc40a88130d4e638cd094e99b51a46ea740d2e5077e4af26edc0fd349936a63d083ad2f9135be1d78f332d5e00741444d3b9006216a41dc7a1075a20ea569c14f270d2aa66fa9254907720ec760883c92bf4244a2291d48d9b1b34848415b907620e42a79688815300d415e80a88253056c094448d8dee5a34554447f821a0a421b7c47f091a164a0adc8e9108a1e541dd815b2b821b4c37086df33b65d9c38d8657003a2b4c1b7410d802a0434b02436f86de05ec69396312e8d23a64748c91131123a6d1b89888c7f183c31f401b87c2006a326c845075a6abc69d86df003914b6376801d286104a60b08b27077619347e18129305e0eec0ad856b0f2a043c29683ad33c24fb418694c11b5206b41dd83691ade056ccf0850b248e23a407690d7194e037c08296ed0dee010cb4148e9b2120dd469b452d8ad60eec2d18d7115b22b140768353061e14b43a3875729c22caa094c8830776142cab583af1ade0da40948d712d5e2b645628291285504a6ab583bb06d21e540ad83af107a3cccd1b810f0ad616f4b5893ed061a257c75f819d049e096ccf58969266e01f409496ed13ee5a0a326c3bb1f865d6c2d1810f346e1934a128ac516562b6407e813306e619744748a968cbb0ebc74b464d821e5d6c2b587950b7a0eb4777830d0c9a60bc32e8da92b4e376c2c48629274d36a61d6810f0c4a45040d3815900c6) (ReplayFast.packedGroup 6 0x2faa3a8c229045608b43a8507596e22eac1c78bcaa0c30f5cc108bc2a0bb2f1c3a6896c8b4b1694cd9505794961b0c5184ff581462c3a359c5d50bbe1aca7e0c68f0fb930863c687cd2a292fce841889497df30845f781fd17e525ae9fd838b12d53d0e4488dc29a270244c1d4cdf8d82344a649c213192528ae496836c91a730640bc88cd8086048a44dc5d534d521ae9fe886a8b8f171c82b88cd155e226c2e388d319be25b42d68a2a99bf04c425b8b2894572cb482b85c711363f040988ceb16523fd456c878d134e1f441c88d7f290a2a5c199839d04fe27cca09815322ee29f246dd7bb1b85234e7e0811320ae226c09885c7165a028452f8b2913ae16bc3c68ff515b2269c3e883911afe52143248a9706660cd4a65839d04fe07a44b6830919d61e743d1932f1169226e2e39057113623360ba8fc0913b0e746f3489b8b8e415c5968fc116522abc4eb8a610f1a4054cec9ac50aca2bec593896d0c72168c46645c7965a234c2e38b2b02621f3444e8aaf16123d0cac6941d133e039c44d996e913b1f340988b29155e2c24467958d072e22744cf8ac512da226ca4e80e72dd5171e82b8fc114c20e7c2e348d39656415c515856b165a337c5578f4306da192c56c8b2707223a7c46d8a9712da0e746f385ab11a627ca66fca2b0ad6417482b4a2b965a2ca45578cdf20ae2abc5948b2d16561d3c515899f1256532c4b6856520bb275c53090151f8133ae2b2952519d541663d19266a0af0394575503f853e4072813c0df2dd9409607280a315c910be2179374981f21342b5876d1aca303c7174f8b93323e2a80cccab2dd94056087948ca01706bc4b24ff595b2617c5964fc19e862cb27ded8c13536069a66fc78d1656337c56c4239847247521ccc3991d693ec642895d29ebb2144aea4f3595965a9c56f48318faa20c2279c4f31eba61ca77ad6a715753ace113940312365a7c71a80cd018e00dc00e97509bb71f3ca044d378752043ca0f934d13c932861d19647019a5b5a515c5a927d527d61cf85bf1d6524162b297f71a8d236eb1b88db0b6b14ac2da8994919f1d3c4124883872a20962d4948a90330c4c7e047bfa46e084c8ab47b18f4620923d6c22124f5118e2df84628ea34bf440c90a886831e3c18b87b082ef1d1c3a694b512d90586096991081cb039444141298f1a58fca3e996a81cb05843df81290f5a03941a08177064229f44eb8409821e0ea4aa7853d1bb614b4204417781ca0ea41a0852d021e275c805875102ee553a3a8c3410f7e0394087900b27e627948be8ad914fa154c57d87d106f26b3a204d00b20290d0607283a90f7e0d04204831d06423284a09827f1a6e04cc3e88fbc881303943df878d0752043c3df83bb1ae25a14b57941f13ae3f04ae68357a69a25b2072c7bf120a233c5628f4306ae1efc3c685b7021e274c4eb89d515b204cc3e89811134e26a44d78899290a24cc47a8333066a0f3413f8283050a07bc0f682750402039453e8ef5335e51a457d8dd912da586c3d885010b461d443188408920b0c5c56240e58f7e60444d3940b021e27d4aa9856502021d1c515812501ca52d401d8f268f5b04a454b83570f7e1e346bf8ad88c8f03f48be452d81ee0a2c072412982c204a20bbc53d203104a61ab8ff5021e1efc5968f33003a1eb409494fb0fa62c9c13c8647158a5ac43d098f127b6563c6d48a7d1e6a14b4127832102ee48dc4018b408c8f1efc09494fb164e1eb4a34896d0ab20d5c087878f062e2b641b9969b120a23c453e893328ce66bc57d41298f5a3ccc00e83af02520eec5958647158a3ec456c47ad86ae1eb455783af07762b1456c83672d6a50aa323c3af1e66007408787a11e6a00348058da9033e4fb414694a906d6191ca2492bb02ee602c69350199bb64056a8d9a62a01703f44f247adad621efc09483bb025a52a4c88900b12da2abc53e8b27063a18ec3d6500b9e660074777856506a53ec63df83170f1e043c7d8896d1d2e551c2c0934c9feb05847fa415982720562800c18d32ba1b2a7fac10f0f7e2cb47fa8a9719da2b641ba81eb23ae0eb4562831723a53ff63d4924c9ff746ac046937d03bd3fd61358a969fe702b42d596ca9fdb16aca5a45fd8bfa19b27f5c27f065d191e3ed857f1e6e159408086469fa300347e84409828a03acaac810b081224327f2c7cd15293f76d6888b89fb706540e149f593ea25b2452c32111492416cb5890535ad3f6618b95090f5d3f4622d95d09f9b399c24c4fc5949a594c5294fc18b4603b4a584fbdb0220de4c0c4fb5aca629327d9d91f14f13ec62d0955c95f3185c57c4faf9eb6642a268cd7709a129e61d68a789a3b0b3c68e48ad8b5e22b2669ccd31f4b086c7ed49f593ea1efa7d1c5a128593e862ac95369f3b0704cfe4255838e095225cc3df097127de16789f690c711cc431443f8e3a10fa7cbc2d130a52c4e4238b1287ef15941fb445d89e61172094c7a702513e3e36c86d30dbe00742f24f8d8ad268d2794cf2923813e2e3b696509f13165cb114f858a9259727bec55b26a1145630485149ef302249b64f759f4a20427b9c5bb32310bf61b982fc9ed31d1c3a794b514a1288e31d8a229ec34f8c16c943e9ebb152c3ce95889eb70c5c18e8aa09eb3043cd6e4f47ad4e2cda795c3af02dd03ee1d786e12da603ec0ad4f258bfa))) (q (ReplayFast.packedGroup 6 0xd4c2a471fae5a0a4a36bc05d10c11b2e11e8f128d771a848a682a121751a8614f82b721cd1a260d281a30ba2002c0be467db3d220d2321c5030ef9185e129816e8bef013cd1545f18c364f72277cddf148912b63b093e6888b13bc335439787160e5c62d44218bfe4eb220fd13b278908a620f9087045241f220fc22b17e10fae3a1829887d31cf47e042f58c2e4002116c03f008e12820e7c3ab311d07162ef81f8831b00ac70c4087810615ac4d2405383763dba025cf171e0a1434721402d805a3e6c0e792b6805b074c0e88f90804f382c116822b21490006016846524aa009c029808725de071417a80390c0a012c979870f02fa06b40eb91bb00024ba424a8df52d1a42a411782312746230413e8e8104a6621a000c6110e1e17b420e864312b2256c9d188f9045e0f9c85480012d1a0632025c04b05eb029402941c5810e4bbc029802724aa4bf438380a5007218140be81ad03ae46ec11982f524122aa433e81c485eb181401c817d03ae46ec11997ab25e6224482a90c9215212b47db40a59e86327a043c053004e49540168465090e123c9749055005e0bd401c86051bea5eac0be92f303ae46ec1f492fd2d1a42a404380a5045d0fa601382f500a6181401c817d03ae46ec0d6802d091e415424392e9005e11941f490a9010e5de4052d8f501490fa6029802d091e433c92a42f580a600b42478c9e838b3d5c8d590a880a74be492a802700a603ba036c6090dad014e8ca909c80975eac013d255005a11947cf802700a60714977806d20aa37d4343804b25e6074c212807121525a34bb292fd237608cc3c040718046021cd0087b30149012e7cf802d24aa009c02981c525de01b482a80231bea119417a91bb009606e403892fd0e365a34854808704620294440887d10ea2214cff80bd09be021626e8b2680e306e4016806d20aa008c232870701b608cc45893a310fe2304052827d010a021c9b090a904a23a02036c465092a5ca497481ad083e01b403892f280db00a40d681d9257a46ec025806d10e221cc9d188f907ce17142fa977f25fe0b9c175939525310716302802d08ca121c24792e920aa37d4014868707d24bf438f968d2152012404380a5110221f447d888533ba4bcc0e2861b237608c405e84a50d76094c37943e9805a123c82a848725d200a4232909525e60bd48dd80db116221fc052808511290bd630281d911f9071638d861b0d02181434481d91f5a4d2c37982590d7506360c682292411014e92a92f900a603be10d905480a74be40139255213a0244a93805280ab23dcbb88f9c80a73e7c02a92ef0e1a00b423292fd0cf2014c9bf81ad01de4bcc2f48425213625644ae93a31242036c87591bb00e642a2077c1ad03b246ec06d823315f24e8c25688c1215209f40e38e8080ab0244016848900a6549c97e4053a5d217c47cf802d08ca014c97981d31ad26774cbc909a80a719e438080290be20f6401684650bfe5ee49d081d9053646ec0b280db0c2e08cc45888b912ae253c44788f9127e1a841f383eb0d961f7c3a584210a16168497f8ec119de03bc94c40279f3e00b48598c9f24aa45cc0e2802708ca123c24a92ef25d217dc20f83e71b86240443d81b300da42a402586d1237500b622290b520c2495485e872925e600b4977870f015a014c58592e9086228f45228df509b21cd468a8a3e80a702b482a802d25de1ca497990bd088a4e3c84792e9083a2f32016c72925e6111485e8039216a181492a90611e323c7426a976325d217b40569055005e342420c90ad02fa4bf40d681d70e0a183c32191bb257a25644ad8233274623e4bbb802d00aa0fa402982f50aaa659cad64d09a16a42f430290ad25fa4954222803902fa075c8dd82330e524bcc056905509f212941008a311f6e482485483d704a23a0451c4729a17a5eac222cf9f216a495485e80ad20aa1ca497790bf218e11141ee95bf0ac211242068d090d0e37d2863cf9f217a02b482a8729218d433e6fa90c9812e2252863d2ef217e49548308a3d09ce29143339085145d42fe9c792e908de107c5e647299f3e495485e80ad20aa1ca497981d3216a18144da8a2f215a37d497e8687212a4ba4adf8d09336a07d284ac70521291ca685a87292e7e2aa2684c6051a121ae285ec0ad193d42d685a905525f2086c92a50b5a1665c1484e50b3a4aa4be410a9172a15f1c3c07a4f57895a3d5a855cf9f25d235a485550ad8e3e56da855c0290bda06ccb54977c95f3036ccae8af8a1371bf4bbd4b0ba0aa4bbc55497ab2e7e4bcc39a8b0b2d1a021c8544fb7810e08bc0278fb6a12b074c10092090d0e008c21185ed2efa386c4ae91bb10f26804bb290a895eb2bd4273984a9617107423785ed27012bd658584e915e9424e30195aea11f11c423792f934e24ba2842c1cf25791866183984280ab186402a818c9b7f36e46df83e51b6941e65b881eb1755172634a99b2850f1724143497f8dbe25fc41a437ba0f20dec5b7837316d941e65d58b71070e2e6a83ad075070741e41ba8383177541e65b7837917010dee1ba837b1731377e518827314712dd683c86c10d862dd268fc4e51611337e68f86c319bd347e6ef86c51a3d295e52b8a8d01722b9a5f1cbe317b2135c5f55083947e02e4518507f96962d3431c8b46a0f72964532863914c541e66008b810d8a) (q (ReplayFast.packedGroup 6 0x9fc1659add024e25b42b485010e9a6394afc8995133e2384487894912560cdc2e1850f03de07b40f58467073623ac48484e12ea62bf205ac009016a02dc0c1896d35ba043c05c8ac483071f3c2d4833b0ab21d34a8e80e7158a1e3c05c83a7021e4f94b57812731ca0c1c6518569132a0c6450988e1123e397c64c40b9990a307c1c38e9e816f002405b896d35ba043c53040b7874a002405a87cf0b520cec2ac874d158a1e3ca8e80e731ca328c183899b063224cc05b810f27ca3cccb578127003a15a448f8a20816f321460699752bca31c205ac7cf026600242d4833b07425f1c5a7827f059a0b2c164828b2a16048c4b680590e9a63944ca88e1066e07a40f591811b4602d460f89bd1cf24f5205ad6b114f211e464240098012057456c400982ba0022051c1eb04d25c0c8e981b1231100263e780a31092650cc408ac5001225b40809add2a56153454b8e5f11ce228cd0180b301722c544bf83d480130e243e785b90b520cec280874d13a6275454b81eb1cbe062c47288e711c2500445189952932680c3f580e901d602dc05c80b50d3e1a5c004413184ee5da2051c15d15b22c9c05182f9152d028e3e78b27152a26744ba899f1222265447088d1113e1a6c098814706760e9423c8ac502121e3c1c49a03066a02cc0f4826504be1af43768183162a0bfc75080a306322bec5848a7d1ec25794d58896c88f35f1cb58950b059a0b2c4b2896d27e609dc31d874d0ad245b2227c38d3465028e05184db089e11e217cc38d1d3d05be42486e12c920e94b27816f0afe0be240cd44312d901fe7c9807e8b3f1e3c40c44e5956a2b7c1628aca839f1bb40e7447587ca167c23a43fb8c7213941fd9366932309e4522495d822603f485845a7826a258a1adc5a716322b7c7fa87d106b5243e3e7813311d911de3e687d117710d6e26b835b121e11da23ac40708e91c8e51e8a2d14961c8c51b43ab875605ba183c74d0b42591418396c292af1a6c34f8c7691f3208441187cd0fa21e446bd48c18fa20cd2267c8b5171e4dec26785929173088489e48b7862a0f32445c63917390fce517832107e5221655d8879b2d629ca439cacf01ca28da438cc6301ca2d1a335c7990cd51f2657180e514751b462328c248ce30204581466ba7e6044c21c4619980a2edc1c88b4c8c2f1f44cb245c5a7fa66ca2d2d40b01dd13de2af9abc85135abc14444a58d7a3282232c7d10f9110e6165830884f7039413d8a2e886f3b840a8441f8d3216921f9c37932010f9e1f984f286fb1f343c6861928e109f62ac874d03671684760415b8c7a3082077c5a131c902f62d0874d0ab2265a05dc559184101be2738ae4800349547cf908500de0f5c6b4800080df02f403792ef24aa4bcc38783d711720002037c06f24aa0f5c00080e501de02ecb0992fd017a4bcc3828aec817b01bc07780bb0da202ec0ec8dc2817703bc037925521923fec6fa406fa4aa0f5c00080e5017a4bcc03792ef0e1e2bb2037c0bd25e649547cf90a9009206b41eb800101ca03bc03792fd0e0a08dc8558dc504fa180c24388c1110a10e4904808902ba02ea037c06f07ce03bc340843680df02f497992551f3e42a40d6800101ca03bc8dd8671046203d4857870525de4bf403795b6817b42a40d6925507ae0004072837d25fa08dc05e81d91b8606cc977870702b6341a0d9c0ef1b861a1c2fc8c9f091e1ad205ed25521524bf411b80ef0bf23e7c024800101ca46ecbbc8957116e4bbc43c888b036602f434386b5091e5db482a40bd81de48246fa8089091e02f21bec37d237607646e183e7849e107c4ae437d8c3603bc34085f921520df44c883e70bca1b54a1c8f7515f24cc40fa934b0c2e1bba1f3c61b01de1a0492a8df51b86342436a437da4aa186c07786810bf23e7c1eb800101ca0f9c33586d5287216bc4e4837c887303bc34386b4886f49540778df50872370a05ec0bd094a13da1f3c419037203bc21b81b325d221c44398029274623e4cf685c507ce1194a1c406f88ca121c03749578e0e255a0d9c419086e06cc01492e89c1717740d54ddf8d024f226dec5d11b790be629e82f892bf257ca27941a9b9f055c7e14b0d95fe39a45864dbd8bb21ae2684c6052d8a34242f24d9990fe2dc26b4c0e514e522364468bc68c2f1bb400e86169a2b32ac09d40e181c20a42684d8f91ee933be100904a93230f7c1f08990929f17e44a74cbd801e0a425f8c39d03e92f3672d8ebf04263862055c08d01552d8e3328663010506360c68ebe96173f3c824850d20a5253ea3c894e95f31d7c7ba495f8c02683a103d16523f6081c82346a38d46545a1bed3ef2af5056e00080e5032209341258ac725ca36641be838b02b6319a143c24b050d2576312824f27b9009e013895e805b00b4926923703aa3e0a251c5d10ba6128c0d3495b80163c42077d2f924aa03bc859875b213919e64c98a4e85eb091433c82f492b3428c101908692af4e6c06d494fb07e20d249fc15d14c5056e0ad8dce92432a340728a3092032dec0728d0691ef291445cc0e515d901be03792e8845308a4d4748b1837606dc95b488f8ac6159c9c548698afe21a2440c5812bbd21fe0728a8c90fb32f40728b6290f737140728bf490eb0ebc7e147b382ba293a3c0cd0501ca2de23bec4fd1b7a13fa2e5c6250b951d861758ede8e53) (ReplayFast.packedGroup 6 0x503a1cbc77112da155444987cd0b361e440ae8fe5132a267ca0b8949139e2074a3196e318aa1af4628962518a50cd65708adb0b360cec19a8b9913ce1a6ccd98995282e508c755433595721f343c8877112da3f944ca899f282e2524a11881d2b5a264c35e84d51aee25e20f7c873011702d42d987cf011607bc2368715158e0e5c3c893fb134e26b44a488a30ee225b428085552b5a135449f8b4b026a0424d019601066a12bc202844d09762f9a38ac46d14f628d40ae8a5288db166c19d8715158e4fec1c589a7135a2264a42864928162524cd98695021e38d4a01877101ce25b42aa95ad0a2213541f1846d0fd62f74177849c8fd704ccb3c88c08e2b0cec3b8896d0aaa20a453d8a3512da1554a0180e71c6a043c2cd8fe508ca267c4c9891b129224ac0ab85810b1e170c28891ab09aa0f8c24d8abe83df00240f786cf949619ee0ae8a6883df00245998009149607bc1b88e9f132507be4ef897881173f0c0048857016a2bb45798a39157604cc3e7833b0f224fec1c5897b134e5214460808b0aaa21bc4b6408b8b36502ccd9867b0c922264ba485b313461384437810f12da509419a80e70116242c0a2851111f6218a05ac1ef016a5c2a34fd6fd18b51a5e5dd815d18c102d60f780090b360cec05a86970d3e2b1c9fd89a728164faccd9818b30ba255c0ae8bdc8d3f15743e7859b067620a453d825526ba26544cf94171292617cac094631882310c35e9625187d1a5e33893fb134e502c9ae8c8b17f919c6b7f8c48816b0e2405a8c8f02ba300205ac6970f9e1a6c05a86708d2f2ea40ae8c4c8ce315742cd935d133e266c4a4893328c665ac091867112c90e263678c0483df00240f78adb0b360cec57087cd15ba1e342ae869b336626544cf9417129220742e187031842169a0f7c00910a607bc55d8ac7159a0f54556899283df0024429836b0b3607bc599879127f6269ca05833b0f9e0f544c9838931ca169e7ac896c871335fc5fe41efb53e0f540f78992816f0eec1b540098d3e2b641b580092fe21a7cbfc884710de25b416c87950ad602dcd7196270d2e379205bcd55143e5fc43a3833b016e2fe45d18b4917ea2de42d083890b4d02de2d18133016e2cac099833b158a0e245938963152d02de19d8c89190a311405b8c1e8d3f0dac0048d550d3e630c00d89888d3f0dac0048d552e160dac00497f1108e21bc4b697f90b2e1d1c6aa833b0d3e0f541b88a49145a04d4522896314611a7e1b580092fe2211c437896d2ff21d1c6aa83d50266165c19d83710f660574531896314cd1a5e00889888cfb4374931850d24f116e62aa8db2839346a488c81c91ee1156616a96428a4f58f44b4450f8a06158c77d44db9f322cea260d5ad1ed61c52227c4e10d8a4ec21d5c135089d073e1d581cf003911e609987cf0b523af2183c10f157627241d68da90a5a055c53c805d1cf10bfe3c787cf0b3615744b6874d30060c1cc728ca301ce0c644cf812314e6252449580812b5a5dd4c5641878f1e0c640c382fe87373444b728d0c866b14042d0893085f30dd4452425b9f3233b42a7867c84ab166c29341ef8d3607ac13691e5310e49ea0c5c7470e9a062a083c0e7020254744b6400980122cd40048107149104c608983a127ca247c53c41078012041c0988a0503070574533413180122b7c004810703060574533810f026233b459883a7153a39bc565413180122cc40048107030605745338f33003a0e9c0878157018e5abc5658d6f1cf203f48be8a830ce6288c098418380120e84be387a1169e044c21c82c90306299cb1693e534b254d40ab858f0246534cb8e805d04b6034c46b9335098219020c1c15d020f2cac004c009148e041c0048b29140a052e0ae8a64820f002456e81070b5200240ae8b2f13b629949ae83a72c5a043c0ab899f1a8e25242b4946315fd041e59480098012060c51b833b1486650c502988104aa25b4d6e81070a9a28b409a8a35071207bc51888e730c2228c51e814b2926420a12ac59b0f9e63944ca88e1145a07be09a8a3514620e24d1941838012060c51b41b181ce0404c01896c830700240c1855d0b361f3c522869b26ba02d44cf899b129224cca318a3b0ad257949f98a2f32d628d20c1c009148502d607381012fe625b2004c009016a060c502970918b1060e3e78133016a002419d9943140a060c52998810f66397c1c3986111c2296c4ca955301de1d1c0c5cfed12d9060e0048a60816f0e1c4b140b58b5202d456c9709074e58b408781570b0205dc05b89c315722b6c6a3878f0ad202e66ac8ad0816f58b42c78581074e043c0ab93e52f8e1e845a79a5914f20b34164825500ba64a48c09335014e584c32040b5801216a419d87cf016a16cc2ae80b7030625b4280874d3006639405c80e7132a267c4cd812311c2243c4a4892b126611342e1850f08ce062c72f95130cf21ecc4de8a6b2d5e01d473c418b94a62afcb16810f05de16047c44183867615742d49add021e298c9ae8829133e296c4a48f6128c6296205cc55d0b661f3c2d485010e9a600cc7280e7132a267c4cd8123121e25244958933089a170c28784d507c602e43c795131946060cb16810f1e660bbc2c08127093615a46e94183a0f6579452640b9958e294c2708f33158102de2ae85b30f9e04cc2d483bb10360cec17397c70226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8cd368747104a1c8a236c7cf024606c4236439b87aa022c00497bb12b602b4c5b81a30d2e0e6ca6997292f6e5ee415e85d10ba64d2c27a86f90e61189e08983050c4e1ca49eb93d503ea1744bd487eb96461ece1c783910f662cf2394c1132b7a10e4091462782260c144ad81a70c4e10e49f981230ad21ca238ac11305aa0b24a95830a8e27335466b8c9c8db74c640d386250e691b2619d812303620b546f98a808d3f5eac30288c518ae06fc0e8919887370e6c62e469782463db416a872718b91696026812686731f3c0458339044e5a7c1d19a9f1236169406080c7019a00742548577051203f42eb812300fe00e446b871d04c236f4c9481a88baf163c2c080fd0bae3d340914577821e0bbcac9812289535a7c066801d044e246c2c8858f025e1604d4f83a31eb225b42aa8501021e166c2d9833b08120c1480a99d92cca3a5c29e98a301fa0b34164812305de00ec66997f51a9666cc4ca899f282e23b44a4892b0b862c343a680bb2b0662b417d84a908ce331a19cc08b067615dc2d283390cf61a5c3a3998f132a505c9fd957d15911a5e2d2810f19da3d644b6833b07aa264c0f592250e9a2b246958a468cf70e2c1c78a888baf163c2c0810f01fa048c17794c48673022c2d28577021e0f3caa381572d5e4f942c0812f0b1e0354c9480a706723b84069891f00ea0174c9644bbaba21cac25083dda716235a19cc3dd003a672425d40d5821e0f3c9f296af02ae33b404580093516175c19c80ad01aa19ec16a9a4b1dc119ee59188d713160e6e39381b481ab1f3c19d80d301aa685409181b105aa2a04051839a86730f3caa396af021e055c045833909e2163c0878ee11a8e03f429d812309961c74acb4339879e551c2c78581021e4f940ab8f590672034c06a800b342a048cae882d50e56235a2ebc5d7002226f44dd817d01451696087942510a238d407e82d933e21f043c58b63002e015c7558151025e27422bbc10f19da3d644b685550f9e166c045833b073e5084a0f89f50a5a055c9f2812f0b1e12c40648305061a02b425d8d4733b239e4c5193a7059217442ec86db0d72135445a85c3071e250c2d2839a897726f41c789d130c21e3450b430d89e21b6c9d399292ca63a9a182c305061a0b2ca9544b1803a034c02e84a482b333a40ac81f284bb0974398441f8d9252ec6eb40b5a816663a045c08b165602d4004808b165902d61b580b501162c9a1d5c1090a0204d42ab8407121a15dc45084b1340502d605a87cd0116002425d8853083e2ecc6d583ab1fc9107e19d867b16922fdc34d985f134e502c20f87e503162f6a33dc1330f9a0cec2328fe5132a2384a0b93fb0cf60e44c2f881f0666346c6c6878b04fe044c1ce83088cf73f944ca941727f6266c49985a9190e311408381130cf6542c4b6467b8f1a0cec05d99750c7631c4c7e8c0c897702d404584bb0cf62ecc62c8d7930d63f9233dc77112da168433d8b49174661acc9b467b9fca2654a0b93fb158902d60458b27016a0daa335cbb301ca365a1c4c69b04da1c4a05ac08b00123d644b680b510a66a7c1c444a59aa20c321c4c389176633f46d58fe50d865fa44ca43898b4264dc4ca899b282e24ccad183891a3626f4cec878d32ea342a05ac08b13ea02d475984a4816b2ecc6bc8fe527fa02d2252c9f51eb225b42d08a8f0713568c9fd8cf4816b1f343c89423139e568467e84a51b49022e05a808b07122922263dac317ad0e260728af0816b02d404582478306292205ac08b00122ce4004824710a6022c598810f35ba25b456f810f0712131c11381eb071e02d4676839f2421131e4c98b7f02ae03340599ac117d10e2608784651326055c0599ac1153a033458c42478116002456f8389048e2ce21c4c08b1661091e25d808b016a38d4087899302ae46aca0180fd239e0b5425d808b15960e2c59140b58676568c36181eb04da0e3c23289a7135668bc5d39485117e091a045c08b071223da045c389016a1f34045833b2a1612ec4b684c70cd62ed45a58bfd117a03ba335c93f098f542c4b6855502261f342cd852d073e4f9426389f117fa67640d88c21123e2d72263c39f02264f94296950b12da15542cd8adb165e27640838c2133b2247c57e863d14fd0e260458389097715ac004941d0cd60b6460583cf10ad07be0f78a30895f5664a3143898116002405a88530712542c439896d095e2b721d5c995282e5ff42634389816e002442980b501160cec1c4950b12da0eac23684af8e9a5ff4bc8446d8296291a1d5d50b12da155408987cd0b360e7ca10941f02ae163c1d581b10e9a639409193f3133e46ac2b489491f122bd42e143abaa1625b42aa8a4702260e7c0ab825508ca2c5c0668a9a871302d4045800906760eac4468f2107122d121d5d50b0b362bbc1c489e920ba2ba4bc88bbd20ea0e5e2b4895d13c90e262ae950b0226166c4b6951d0e9a3084ac280e715d218ec1b8838f27e654ac2b4830d1a06064465b433590a66a720f7c0cd147d02d60048b33001202d40728a4a816b0024570808b001202d42b581ef13ea4d744ca867b11c219ac5a883ab073a2e020f7c00915e502d63e7808b0b36002419d885306d66a741c481b126ba267c4a4946327e615a45ec815d18e9022e05b8009016a022c0f783350d2e1a7c2cd833b072e2e645a1869b0b8a) (ReplayFast.packedGroup 6 0x21aa0d8cab915ba2a2c3a68882835f0cec002810f0aaa1f342cd839f28422b740ab93e50b1e03bc0d88995133e049c2549417129214ec25895832cd6170a0cec08b00d200144394069821e214403441218ad6043c3cc93f12a860c2c332956e81eb2144325812081ab18f405d407f90a21f5a002c00506d5016673a979d1be5001600280090d9e0164d4f8005001201fc59b83d5132607ac0878ced1eb225b43e7833b03621d34091922505de0b5c014407f821e0164034da9f19da38d4a0182ef05aa1c4a02cc00500121b3c1e780590116043c9f2954702ae15dc03480cd003a0a2407e99290bae048c03f803911ae1c746de8c6a80d33d644b68501079e551c2c7812f0b02043c9f285772d5e055c045885100b200143e7859b0b66002419d8ced00d264a4cd784bb01aa015c7a58b3701de1d344ca899f11c223b44a4892b346656b4c56838708ce362206ac12305aa4f0a034c08b10a2035402cc00500121b3c045864b022600143e7839f02ae0c1403983d502260e7c182815700ba4f942bb94210b1e0124004852d2a1625b42cd808b0676334c46b97f50fd21c9c395871d133e35dc4a4901533b239e400f95ad0a76628c2eb84cb059a2f8c5868d250e9a2a1417d9068800b022c00283390b360cec02c80f506e20f3c09082e300d20b5c16a82c92f56067404081af134e26b4a05894933661a5439b872f09aa1b8c2e195ad09f2154c40c41afa7f655f4338419daf5625949bf97a912c218144b6872f1f2a607412c81c280d3022c19c800500b203d41e7812105c60dc43e7833b033a06bc389896503d2092cc94808100d2076c0f0899501de196ccc7896d0e8e062c119419d81160ce4002805901ea0f3c09082e306e2166c19d895b015a00d4a6991ab0122067418081e104c61af436a88f9134e502ccc799b30316076c66c820922910c0612c93190e6a123c397419d92ca020c27a819c85c70f3c1b887cf0b360cec53b812312da06c416a85550ce20e6c3c893fb03be268c4d3825909aa502c2e48732824304840e586652f565e7c73a896483975d9c3e082d92a55070e0e881b7239106be73a824b0e25067673a81af1c1904862b595bd2f5e048a07ac0590116001419c87cf06760f54428812108da067407a82d705aa00e4c1581cb02e657940e181e900d22654cc781db01de062c4b6823387fe148a0edc67127f6269ca4288c1026610f20e1c3390116001402c812106760f54428846d033a03d416a982b039657940eb81732a560b2416b87cf038609843a286bd0e3a1c942bf88f910d252d44d389ad12da502c4a480ef161a56b20e5d7ab05920b5416b808b001225949bf97a912c2174cc5a86051d1a25b40ed81f903960af4a6785b083b7315c66d81d123ae6454c1340f58b3603d4591412187aa256c09081232356534c048825f04ca3bdc0eb871d18ba06761c5839114a5048642887cf067606c407e82d52b2619c4af880910716099438e8c5c81eb07a4034899533661a545c7821b117101a6470941711824fecabe81351891016619d800901160ce40028113073a0c14394804900d20164a85896d0aaa067c0c8819d1d0a1f3c2cd8c9101ea5c740ed823301fa0b2c21c97970242007ca57878b0f3a07c44d199a10bca1354ada8730846707a4089952b27e60c242b4827f057a0cbc0fc889511ce60b44a4873109aa170a0edd50b12da1f3c1c881db03d2044c3e7952b27e60c242b4827f057a07e444a982d0e621354ad6894112862384a05833701de04cc30c40f5aa1625b41ce83d51d0a1f3c2cd8b2319a6235c1c899b30e561c744ca826501ea076e0d88a6481eb14042cd85b327e614ec2b482bd2ede132c226890f145901a60c8839d07aa3a143e791ab006a534cc2a80910ad209949f9871d036231741c88a6480b3044c07b828b340d012608982d50592681a002c33901160024171805907720f3c002802905aa699438a40298e26621c5c697170f5a40c2002ce61079e0cec14d97bb12b662dc01482e706e21f3c0f591f9211a4794118823723262084180931903ae269c8f7921d226a502c002998e8053542cb2982e7325206b43e7833b0536048c0d882d503ce59bc4ad98b72f7639840f58f7f23f2423490a8049005201a419388dd10ed01662cd833b07aa214402c80f508da01d473094e903b6621c6748f9903ea17640d582332f561cc426a930b0ce21e446948d7f087b04d45a64233a8da2e3c637945483b707ac3f5900d122a075cb90918f0e3a08cc90740f580b253a41ea83bb2f76256cc5b81db035a1bec730843d03d624540eb97ab2416422407a918e83b71564091405987aa1f3c2cd833b02260c14a85872900b225b40eb81db0aaa133c3f581e9310e3e6439887b309aa56b44d189410f1623847f58308899f5eecc5b843d8f66398462e81eb122a1c748448237241d0b8e19c808b00120b8c1dc83cf0c960e6c21e89651cc207ac134924523ca621c0fa97c32e2e4f5c6fc443d879e192c1cd97bb12b602b4a6982bd09ea196436d97b712ca028c730439b8f9e1b22171c3390c4e2594a74808b00120cec1ea8851073611b4bca843d164637fc0da988733d207cc0fa809b057a17642ef84cf05c615a421a87a50af65fba21ed7c30d3e5ea2171d79529d22c8c0da988703e607d45c78019057a177c21e8299338a)) (q (ReplayFast.packedGroup 6 0x24cc4d3948506f2156c1a087af0c6a18c4ba9857101d61ce419940c184ea22da05ec07301ca00240028365021e02f4bad8f33003a28fc4c888f7148e197427080fd325245f4339978709fa49a205ec10f00e603940028365017a03045238121335e28dc47b83f31495030605e800528d201cc0728365146e25b447b8a4b148e165c1bc80c0817b043c002946900e6039400483650ede65c4a1280fd017a0484d0a89b503db573411940bd821e15ac095806701ca156c51b896d11ee292c2cb83790fa202f2090c00506ca1f22039c00506ca01cc51c40eb8ae2165c4609a690eb901ce0028365001216cc3ef833b0b3a043c09094fb10e627144e389c933162bcc09985010aaa1f441048aef0f1a012455d838b27f6268c4d389a9290a1924498893311820ccc226867f00e607b4141828515c64d24cd78ae714e6682425394e72a262b9448686330bd62c1c08583e32ab203ac288407389ba138c573962f15c9012608780052b1e0ea4b428729060a012403982ef033e34b2104c10f0ad61dbccb8942528b203f47934121821e1674004800506ca1f7c439998b11ee15540908aef0412664457185c3128225144899417126609245798d6f060e64a443c4249aafa5b641b88ea315cd0826002836515de23dc08785bf0ad266bc60b8a730c76082442c86471add082676c927532da59d48a493cd0cda49ec2e98209044247946fd9030824300141b287df3316155447b89c910e6043c2ce80092ad615ac3b79971284a2bcc09581af01fa1f4403383712b9a02f41199a1515c502f627494632e9225143c585311206567a004c00901ca60cc00480e5146e00240908005021e33b40728365017a5d6cb7388411242291c51a81eb062e47e20edc26b30d902f608780e5000a0d9419d8383124226d4525826b03d61f4405e8a4730221e344d783f111ea04bc452954702a228bc1d980b3325214b420f8ee1147d02f600283650ad602f40ed412181ca28dc002810f19da0394a34836502425d6c49084ef12da23dc52381eb06ea165c8eb91e5075a34ec4178a3523be478418b878f0dfe1bf46af42258c7225f2090c10f01ca00141b2892111ee005c52540c18fa21e34ba4401783d6005a004c00506ca3f0c0028365147200141b288730012030419d8225108236640f5810f19da0ec405690252035002600283651b320484060810f19da51a41248a3903d6001c08785bf157623dc1c3800904da2b948eb91e50b5e34ec9ab882f23be478437e86c523ba2b9c7c696090aee0f74ccb424983d621641d991e52d2209b45634121818200141b2833b02425b9c112caf31b3228e40e5c8731b062bba090c0c1000a043c6768365024268a4ad983ad1a7604e4024857711ad04860608005021e33b41b2833b10b2048411281cb15e5089683c84ef23c9072e4398d7f08ca1e346e64121800a0d946cc40c1800a043c67683650ad65094bad95b905aa02f41d981572356235c4018712817b043ca1282cb0ad656e4002876f0f32048479140b795220c2a00bc7d106ea09ac36195a3134e26aca4288bf2102092409796068013139c1124005800a2cac00b800500122ce2051cee11631005e05b8017000a091a00bc017000a2bc4113810f000a022cb4f83a3353e0b2448d80c135ba0074097857712da0a2428080fd22fa175c05e4017802e028c0028adf000a2a74002833b149203560998d7f1a521e346c940a3802e0dac087800501160cec1cf94212a161ca46768305283e4f940ab812f0b1e0bbc258830d153a2b7c0f5838f07e240343c69a6c802f001456f80d5021e509416a82d90ad604ac002808b06d633b44288fb103965e543319797002e3aac0518a8281ab022c74d836a817b2924c958b0106b62c3a034cfc10b2500160348009000a2cb2034c36b000a2b6406a80690f9a001419d8b29017a2d2409a839130be269ca42940b118261740778bdb12da062c2b281010fca510c101820905ae45241e7913c817b1e3419d8d7f152e02f412c9565134e502cc2e878d161229840c5964a817b0e7408981070b521e3419d950b2a5601244b6954f061202f43a680bb059a592c17d8c0c81ab01a40028f5912da03542d0810f067628346d58bb304fa1d3405d80e7104a049c1b885692d5e4f946d0891f30e9035600280691eb225b408787cd06760b8c5fb89ef0f1a03bc13e899501ce505c09393fb2c6615a45d18b7908120352171c08b000a01a47ac896d0b42043c3e6833b02660b8c113969f07460b24d4f891b0182031c00e8577051203f4c94917d0bae06bc0918a5f09f200e459480ef0e9a02ec4ca862d11c2505cac186bd0e622fcc6de82610352628c13f82cd066e40bc0fe8fee85c73d644b6810f0f9a0cec594878d020e03bc3a695851afe049c4cf8371071626f448d85691256055c9f28cf50b02163c2528d0b199612c41868d0e85931b8c65040d58b420cec5fb8bd101aa2d8212cc38b07223112119c10f32e23c0a0edc3b3035f043c4f14121a83a551416c82cb024101a6034836a81eb36040728ba280d3022c03480f4833b0e443e685a102121e4428085b70756557a002c19d000a5c2a0cec19d00120014570419d9eb20674002887312da0cec00281af03865a7c1d180cd018e0074b578ab915ba02f473c831914e1070e3e681b1176e2e645b780ef072a) (q (ReplayFast.packedGroup 6 0x22cc02196f68aef0db41eb406582a201949ac44798d1206942ed8b6709ad0a3e2838793051e021a067c3a32d3e5abc16a40c1819e00440608e35021e04c4755822707bf213414d8ced05de35b438940cfa80638d401b80c10022043c098825507be25b407c8eab08f2089c0a88139003e01d4067447980220304098856b1d56500c12a83df12da03e471a80370536339c08780571ad611e4d598ee1003e023404b85bf2da20db42f185770ba259d40c081e08aef105c32187b91aae599c6184479821e500c71a81311ad6033a1efc55507bd095679a8b388263277c4e096a71385033e14d836d19da0bbc06740c1802203045508ab7137e2a8c3c882c91d55033e60c968281835f2c2ce810f35ba25b42aa94031c6a00dc073856b0b7e0304b4f969902ae054411983710b0204bc2c5858f027201dc02d89a50f161e5c09884cd09a6135427f86bd0de2033c2e194190d0210044a18b3915c2128444c834f329904c6a0180e7021e6b744b68eab1c6a00dc27e81310aee5742098c5550b3a2bd42e189411286505c32485113256558c58d8b3315c211e458840c18022500c0879add12da15542ce9971001238d401b80b300ae0304d59825906e2264c098857b0bc2007c7708097011a30c43188da30ad6043c2df84170aa21e2c1648b1b1672095459945e193be27644e089c335b23f544e54131829e015c00485bf2ac2007c7708097011a13f47e886b71861030671a80570022043cd6e94032f2e65c400480370b7e0b540d180c11326053c09885e30bba55842f085b08bc70b5400f8ee1012e023437a9a23028241c480d823d200504c60089971280638d401b82d500ae068cbcb810f35ba00242b585bf026215ec2d8828f05321a842f0801f012e02342f18c308bc3178400e86f12c491a863cb953c8bc700240c8939d2d05064626b8605095904c60089971280638d401b82d50182053c4c980570166043cd6e896d001216fcab0801f1dc2025c04c808d318a04c461885e3032218c65708adb35822b522f1c593051e4e1c3ee428f8ad61d8c3c99ab68323001c0c881410656384a0c8c6cb1d0d04c62df8d4d0a0e686a060c9790bba178c2f089bd13be27644e082990de21a82008c0112f8e50842c8839f021e29e4aab8849283e27d40ab95f3120a25b4b298b4f00ba1e842c793e52d5e030414b93771aea03342f1828f01da04c4b3996ed008a19246a5894315ea56b2066c92915450046a10810f073e055ca0f96af13ea033414d909f00226b14482896d01da155414d8d752ce62494a0b83df16722cd419a967f03220c7c54143df9bb658dc57043358c622ce2008c10f13ea0cd41cf96af019a0a6c9f28157283e50842ce83df00224d340d7896d0a76154cc5180ed052e1b6c371cec302a62c8236dc58f096227f426584d50b86333c4a08b37165e2a6cab88adc819b043c1cf93e502ae507cb5789f5284216740669ac5120a25b40608ab7137e2a8c5598ab533b254741a780bb154e039c31e891f14d90336087839f02ae02cca0f89f507be00449a699d912da030455b8ab115462acc5539ac109d22aac98580cd150d0f7ea10858f021e0e7c9f281572d5e27d416a84b11dc217741ef85e1137a277c4ed86f10996135498589c28daf211c41b46d58aba25ba364c3d502a60f42354c26d2e351a8e718896c8d431b0c1ca8a1d25391a7e1888df08d2f0e7c33fc36d07a119c607297728cdb2a349858af28cbb215c1d992e48cb367a47cc95a68c8f1604a2845c58b8a508a31ac0e506c60d2c6ce4631953a2cd4c2d8ade851b0a3475c46279a924af230ec17105c9185630a8b3687fb0024514424f832a093c1fe4619874e096230acadd27f62b222ebc5a9121d17260478d1487c32104351433987c20ce2193c32728290c2610d83088ab300247f344d780125cb2267c009275d12ee004969c89730024a5f44ad801253720c3c7d134a5042e085818688eb135c23a42b185621a82254c0091455129e1e79236817b1ddc05e446d849a1b5a21ed4691b3510e63c984ac883f0024a56440980120a5a1ffc0090d510fe6004947285c3002417042e580120b9216fc00905bd0b7600482dc86db00241b6436780120d9a1b4c00906d10fce24a9092804b0024012406b801201aa1eec00927510ec600497c48757212c3b5439b909a18721c1d6af1cf10d969f98b0486b70024b14408b8116629219cc3f70c2903ee25c80fa866f0de44774327afaa3a92086c509021907060e08e1a861b00dc5054309b19e3e92002c0052c550c1e0028ac2860b0024c054301869e25c217dc0bf1fcd0a3e2f1828e85c732a465942d9869e217216bd4ff34590b56066801d2b990b36b4188952e8d097eaa881912a4e097a165c3a304b10b26099834b07e10a161a58ae085070e54094427589d22b4212cc00907a1082600483d6824304cc1a58d28818343b4004c0090182290a075c5af26f6621c0fa81f32f76026c25085d3001a2ec420040c180120394002836515d502f61fc8d4e80e71e3c2aa850128ca0bcca3d4049afaa16bc2b58e52801300141b28fc3001200141b287df06760a6c03980e5017a53eca34810f146e26c44d989b512da292c02482090aaa165c1bc87d1146a291c48e93fb135e23d40608a2f335e1f2407584e3147e58bc51e40eb8fa250444d689491352) (ReplayFast.packedGroup 6 0x264c00f81392c12054405981290346056c12a96930daa2b820adcaa7156e12d4555412995422b2c56488cf1599048603b80a301820044090884f0de26a7cbca8c191ce9048603b80a30182004408781310de204840948565024e06bc01b80f907465e540ad801f027258240a891bf10c20db40bc968282b7043c2b2812701f2140c2df8057134a0544c5885812876178465690c3036904a60088361026216744b687830aaa03541d182892d5e00dc03e8039052212ac5538ab71566056c55a40d586c2035456f81c315c1035609480d50e2a2adc5599585156904a633d86430e2a2b32090c6f10ad6500c42889ff0d0103be1b68a2880ef0304008810f00126b741e883d712da0dc44c983a310a2213c03b99af02520354090966301de0b2459c40ef8aaa14042ce85b30f9e0d3c3a6958501de260c1808ca3160626544cf82ed125e252420d85c280ef030400483d710a2043cd6e884f07a20e8c4c9837112da028c00885bf2f2a04a406a81212cc606ac03b807d0ad2020cc6680f7020e007c54181392c12061418c81512d823fdc0a091a6835715542ce81ab066a2a0cae58b008243048459b412982522b7c570813f036106ae3e7834f0e9a56146518a850c7a2c0a0d1cb3715fe695458b40d595962b24ac28acc8147028c06a81a307461b2433f41a3821e048c09585650022238cb218043018218c40d5995e81ab043c095856512da048c0738e350182004400483d107ae0dc44c9884f01aa04a2051c10f025615944b6812301ce154c71a80110146068c1d186f10d9235d41b09673124a1924a0b89870c2a544c272827d1599068e087812b0aca048c05188e30022068c0e481cd07ae1bc46808e74839b264c087812b0aca048c05188e30022068c2a98e3501820f3c42782750f061bc46ba8361030a46e20e4c10f0256159409180a311c600440d1896d01ce154c71a80c12d5e0f54082884f039a072437881290c862b74570994f15bd07261ea884f04ea010c1c386f1030a072213ac6f115422b24566994f1595073642781cd04ea338c2cf8cfe84eb1c5454341cd99f233846ed8cf08147043c095856512da048c073853b26a638d406080110b3a002407e80f707a20f5c1b88993109e07340948275050a041cb3189dd16722c0425980a300c90a160878b3713b62bfc3c880651dc212cc58b40d5869609d40998285020e035459c42859a522cda13acac9020e2b2a0e6ce35021e04ac2b280c100120f5c42783d10746004423c412995ba2b84c9e8ade81830044087859d0182073448b8129335e04c4153899307461a8437c807500f61c8c09380e7286e09d44b680f9003e04e4b04815110c2264c354828484eb16742aa82748d530f3c35447238b3a154c2b2896d01da09d237cc011021e167409581230aa61594073896d04eb1be427482750e2a2af237cc5c3199e1be44a046a1956e2a8c5598aa709d24c2a098c131137d0a9e36486a0825304a400881cd01821bc435086c907465e5408785bf18320bbc73a81b5079e19cc7b18435054e5ba418647158b3e3d1a378ca6d14e229bcb538a84825300440e680c1122e1a84087859d02564d4c2a986c90ce60dc44c98729025213a458146318ba20602094c6730e5213a455e8a7502522bfa0e6c011039a64a4067877d021e0734cd780c1001233b4142c3d106e2264c38a846504da2b7456882752cf907360e68009002218c41e882850ed6264a318c10f07465a7c06396af010603f43914285821e07341779add12da155400486a1018200442ce83d113261bc43188a85159a0a147238b368de3002408783d113260dc43789add02a204542c0858f02721d7407e801f00ee19cc39484d52ba22bd23aedadd024e020c25d856900165eac9c5817d0e5222b457a4631839a004408780570eba020e09385690106003c01c84ba839b18c40e6477d95b61e94599475d8166043cd6e896d01ee03f4391801135821df43ae89c11d16270a3d2cac702422a623bec10f137a3b845494631801200441e889930c621dae3d28ada8c63043c09180f701fa1c8c0048ced07a2264c318871595c20a1494f46318c620794087812301ee03f4391801101821a8400493530e2a33b416782db07a2264c09585372b7a16fc361876b2d3205442c08591027253fc9e88745003e377c0cd877d004e4cbc57a814120c51dae07b80fd0e46004402e8e0b0eb918c6087801101821a84004935335ba25b409180f701fa1c8c38a83d1132604ac29d862d3196076403280b31dc218c43b587a596660484563476b821e03dc07e8ee135ba25b43ae8b1b04da113a032c10f00c91d7607e80f7021e6b744b680b31dc211943184715ac864f0c0f398a703be066c0a898e729fd073609180f701fa1c8c0e68123021e4d4c060867301ee03f4391800900220f4438a89928e53170c4a094170c2a598c3ae963f0e522a123aecadb2afa2cca394d76b1d6a2b3238ac6891eda1c52391c2d52d3d1be6a0b86148de326f44ef89c113860e2c37841cd80120f444c9810f26a60304339801119da1be40e6871594e229fc2328a848df3068c4ad96828de3277c4ec89c113b604a44dd46db8dfa49b2365c17d0c0a30c2350c0c110a615da340da9f021e178c73a436186c22ad41a78aa286c30d8412a464399a22ada2f1c5bf1d12232cc5745e1b176)))) (q (q (ReplayFast.packedGroup 6 0x724a1b81430b5a3ebc213414386d2031c42d814325320004aff8d451ae2230c95e41c9838625b4087949a838701dc2ce855d01ca0044cc885c31286192403994cb1ae10486072801115c503562ce80770aba039400899910b86250c3248073154a532c4b6856501aa2724090414386d2031c42d92f280e700440728aed00e6043ccd781cd01ee03f403b87a700e61574008859d01ca06ac0a185c3131a22120a1c1cd01ee03f407380770f4e050ca34896d00e600242ae80110b3a03944e48a730c7606ac2e18943128e19244ba967303861d1c42c8af30c8e4c2c0e441ab89c201bc0d58ae701924d2a0e6c10f291201ca0e4c889124106ae26a84e100de5a8c573801f01864d2a0a1c073021e66bc03b801101ca06ac0738101028625b20d5c07300ee1574008859d01ca06ac0e4896d27c601bc2e1894512660734cb58aba839b039465f8671105232e20e4c01101ca142c0d8caf115760d3c17f41abb4ea01ce00880e515da01dc039810112da039c008800901ca66442ce855d0b86250c32496730e8e06ac0d89569128e25d407e863901aa1f4c00880e515ca16bc6b78817151a1a5413687188363039457141ab80e6039c03b810112da03940088143aa3a2bc2039c01101ca2bb403b8011028601cc3a3859d01ca1f245af8aba80e7050c03b81ab28d225b42ce855d01ca0044cc885c3128a24cc4a080d500120b941a5938b0f922aec0d883af1e66608c0398ae6828706aca3480d50fa6050c00493db2d6256a40e487fb05a2196469341c992da002400880e505ca0d2cacd81b1b1d660920d5c59d00ee157407280113322170c4a1940b15da0044072935d15e1050e2ce80770aba039400899910b86251c4ba89451266035400487a70ce606ac0d894690fa625b447b81c302861d1c3d5878f1575050e0e484ff21fa4bac98a850d02864c1caf0905e839316bc40b92732b8d070e41d86bd24e61c5a0d8c67310b6441a06ac59d00ee157407280113322170c4a094171226043c06a8aed15e609243e441abb21a369c6db40778022039403b8aee834700440c8c0e515dd01de03b81a3032204c408798090ad600446b89ab303560ebc0d741ab81ca29cc1a38abb15da04cc43f85e304e20b1c0c291a10f9e20fc57841a381ca0044cc881910262043cc0487950ad616fc6b88abb0502500ca1b81a3107e571477592a30aa212f427e41a381ce167400880e515da1f24a31894111c20d1ccc8810f0b7e0da45788edf25221f3cc009a310aa213f44b68371082612fc07f8968832304c408798092eb606440048011021e0394a129ab3342a2bb45788abb01fa29cc1198129069e3a243b3887e8323043c3ca8ef32eb66024a0180e701fa03dc2ce80e5002266442dc85c31286502c44c856b0266043c0958aed15e2181c78f834f0f9e20a43f484fd028a54845724131821e60242b58121875a06ba03bc01100ee0334098812082ef1e642df97cd0ad6043c095941d2ca606bc03e830d0752339c21a94ef1e7504c63cc85bf2f9a15ac008810f01ca04aca0e9653035e01f41868a730752339c206843527aa3cec4fb81b4824300442df97cd0ad606bc1d480d58b3a039443f8aed15e612bc3e440cd81ca35c477a8af2818f0d1c28240b981722bca03bc56b0022043c2ce80e500ee1dbc0639ab3342a0334094801101ca0ecc4e481ae819b15ac087812b284a00dccb880090b7e5f343cc8f3127e23c7c1198cdd237e218418582cf2d05031e3b7856b021e04aca12803732e21dc4cc885b90b862504a0b80c1019a0ecc063807502424fec50881ec818f1dbc2b5810f0256509401b80090b7e0a3cbcb8a25018e05440c894fe819b15ac087812b284a055c066805727f65e5c5088382818315ac087812b284a00dccb880090b7e5f343cc8f3127e23c7c05b807528a608ccb6088612d0502de01b85bf2f2e021c02b88ca80ef043ca1299710ee20044072885700ee02dc0609ab3342a0354094c56b021e04aca12803732e227240f641218ad6043c0959425006e65c450381ec81ab043ca12997110ae01dc2b5800901ca0ecc066838b0cba3ca443f81850ce103362b58a07035d0306008859d01ca66442dc85c31282505c05cd3fb157502de00880e515e501de2b5810f025600dc2df97cd0f323cc460594ed05a602da008c077140a030403b801101aa02e4066896d021e58b42c08d552be60e9c4828156819b167c55c40b9821e01dc1d38157019a03540608077074e58b42c095f30242270c0d7856915be1e3c2ce817701722b6a090c0c100222ae206ac0c100ee355456e40c1821e01dc1d38157018224a4b1685811aaa57cc09080d50b3e24144b640d5821e01dc1d38157018224a4b1685811aaa57cc06a8b348243043c03b83a702ae0304494962d0b023554af9801102422b2c482855d1bb625b2090c10f00ee0e9c0ab962d0b023554af980111b2603563e789050d45030630c807681470d2c56f4015b5ba048c041801509765ea42ea8299000901de0608011021e028c03b812100f604c40ad80d5109e1b241eb8993095233b417783df025225b421e8712825304a455c859f15b904a638a8ac9159a598c16440d58146048403d801100ee04c40ad8075021e66bc06080ef025203544b6415b87460a22094c01106c204c4087859d0aca049c0d780f906e2) (q (ReplayFast.packedGroup 6 0x3944e48aa5003a065c55d401d802203942df806f003a00d43d3803b00ee02dc5728aa51392140c2ae8569021e1674c8380b915e21474b7384f315e62b9c26c98850cda2514777893331fe1484539874730d102e6072801100ee2a9401d8503006a157400e859d2946267c4a49653310a29cc573994f081653ac57940b78ad2565427a85ab07da50fc19c849b32263fca03bc03b003a04042b493f8807700d4008803b038600ec01a801d00de004405b80772dce04cc2ce85b301ca25b45528af315ca14041a380ed299612dc3e88ccf124a11a447640778f4e15a408780e506d234f403b80c70f0616c409681610f420eb478b95a7129654a4231925302721bdc0699207214e08ac49040b7806a0074037801109ea25b405b96e70d5a1404099859d0b6603945528af3068e532c25b87d1124a02843cd88ec816f25b42ae80e515e2376c552403b816e00ec01a801d00de04cc008859d01ca25b40648ae5006a00440728abb00120074037810f335e29cc05c94fb10822a340c2834b1d3102e60728abb06321e3c28089c5138e1574099859d0b662bcc05c87d10716269c4d489312d7653d4324893311aa114422984670c6e18cca89810b0a221d2407499548193140455d89c9001215742b4810f0b6613d42d786ad32d22bcc05c87d1134e26a4498864912661134cd7849f160e29cc1f183ef2a26539c28887470c5a039ca7f8817024a0544aa3858d04ba46fa05bc03b006a007403781330022167407296e7001215742b485b3139225b457983970a021f443c68a8d0cda58cc4d3864912624fcc07396730a221d1c1f184671baa2b9201dc035003a15a400880e512da2bc4a8e80e727e6032201ac06f0022043c2df80e515de00ec4b680b71576035401a998b0eea040457982e1018309fc4b540b7803a5d0c0bb403b80220394577803b0aaa272400e806f016e2a940668ddb126a2bc205bcaef139215a401a81af342a04a41d9403b8aaa01bc00e86630ad2004408780e50f3257243e2998115e61d1c578834f1e7e06ca00ec0c100760074037801101ca27245528abb016e065eb53969315e62bc40a1c3670205030606085650a06043c0a183ad1cf637b20a1c01101ca03044e48d37151a0074552834700761e9c0e58af2818300ec00e806f002202de2ae813301ca2a943e4896d068e12dcc338ddb01da02845728af1199e16bc356997d018100ee00e806f0022043c2df803b016e03560728aa515de2aec1a396a715e6065cced884512a61e54546850f14e60da4a8c40b781ca16fc00880d5007601bc5779a990f321594281810f0b7e5074aa281af01f203fc05b83ad1e3e2bdc4f6403b803a01bc008803b019a03942dc8aa515de1f244b68ddb01da2bc4ab496f515c900ee00880e50b720074037810f154a2bbc4b68ddb0f322bc4425941d2a8a575c05b401d9eb201bc008801d0076050c00480e50f9225b457281a307ca2104c5e834b25d1068e07287c912da2b9449e8af0828700ec00e801101ca16e40a18d850b3a03943e48af315762b9427195aa828703942ce801100de00ec4e4801d0b720024099810f0f9225b45798ae509c6173c28087d10cda1d1c3a69a09075241645788ae7051a53f416b403b803a004408780e515de1f244b68ae52fca509201ac9c913122bba00ec00900de007401a803b32d2032600880e5036100ee01a801101ca01bc08789c9007658bc1d981572d5e03247708383010703f404181228077039400880350b3a16e406085c31282505c05c403580de043c01a83ad34b229e4c8f86df034500d6296801d00220394037810f139200d407e89e50356115cb0484f1028500d6072801100de00744e4852d0f4e043c9f981230a7600d40d5845709e2133477080390076565cb2683048357039400880c1035500d608783a913ca3bc482c941f051a00d401d858f1cce12820d5c0110b3a039433641a3821e4f94aa384b102ad0306cc98ae2803b01bc087801d034660244c4401d8022039400e81911392043ca1280fd0ad656e4cb8801101ca16e403785bf0b3a06bc1b883b305aa08cc0a880750b02163c05b828f0f161e5c51280c11f9a1354b5d8af281834e2c19882de803b01bc008810f0b7e0394296801d08ae582427880c101fa03540a1c01f1dc25b3a06ad7cd141d0306087801101ca5094577401d8012043c00e80c107522794b428ef101fa1294091824d006a00e4b4140c1803a00240878aef284a55143cc80c101fa02dc16982db00ea0c2c119846d237e5a0a03bc0e506d2031c3d38d3d0f06215497f40738d965a0a037c01101ca2bb4008813300ee03540a180730b3a157407287a700de170c4a18899128a24cc0d581c92816528c5728abb15e257bc3a3852101ce65ba0e4c55d01ca50fc3a395ef157501ce0a1807300ee00440e1c96d01ca2a942cf8aba82870354b29859d00ee157407280110f4e03540a1896d00de170c4a289331286502c2b485bf021e140cc8381ab2946070c4e48a7315e23bbc31d831f309a16b45468d5f0e8e17f4a1d827124d21e2c21741c3802203945398af129b661320d5c0e5002201cc552406f80de4f8c1fb80f90355050e06a807300ee00440728aa501da59c4b298a7282430da442d800081ab01cc03b855d0f4e00442ce80e53322170c4a280d5024218e40e1896d0aca) (ReplayFast.packedGroup 6 0xee2ae801d017200ec5288a6914b2653c7da403b8f9e0d3c2ce803b1282250c4a288992816240c06687e881df15741a7801d025203b600e8a5a8037006c07640cd89c6156c05b8565069e04cc2ce85b32bd6527403380e7028a11cc235817f08510306064834f02ba006c02c80b7003a0334077810102ee296c52980c106322934af296e514b103063c7834f00121f3c00e8983257a1d1c42482e1018229a20bbc55d14b604a64148a6281df542c05b401b80b202dc281801d0ac603bca50812d108e20dc0bb87952b86555c35e801b02ba31e45008c4b18be30dc61297fb16261d04094843927ee5834646934318fa67dc60896111efa31ca00dc0ef00b2060c05b94a1025a211cae186bd106e555c0bb801d02ba5fc4bfd87470c5a061c00d8128830f554c4ce897506e20c0400e8c47126e296a0c1c0ef108e02dca50812d2aae1e540bb88370ac60164281801d02ba314c4fc8c3b2ff61d0409493f70d62316c9a1869925ae4abc17591cc81df03bc064417f8a5e175a077c0ef020f00740c140ef82ba0164077817f032e061c00e8a69003a041a0cbc79902fe02dc2b1801d0346065c53141a38226158caf5949d0f32140c1ce90590346379c16998b30f8a1754964866f1f1a15e4d3b4197869e00742ce81970ab6518c414894118f655c460e4197803a29a408980b70a0600740cb952914b6278452e419798da306c7579ada830f0074528417f8ee202da094c6572fe1031e1d086d680b30574063815d003a299c05b80590b560074094817f1ed2294caa99693132a2944a0b800927f6620c534417f825202dc02c855d07ee16ac00e859d2a1652740738f692aa60b644cf80a11292170c26a817f14b20ce4c9a417f8aba170c26a87a72ea6297422b997d0936599c9e7836d1bdd04a602c80b70b5600742ce812914c63da452996930f1e29446ac810127c62962094c0b70aca01642d5801d0b3a542caf58a631ed22944a51899f133625244999463309a29640408a4c81732124756405982ba02dc02c80b9003a299442494a1025a555c1fb97f12ff6676cc3f900a80b302e4076801d2e1202dca5086d7108e04b4aab87952ff64fdcbf8815d0e8e02dc1fb8999003a299c0998371003a16741a795f92aa6311c4cf894928c604a4b08896502fe0162094cc2d31a630fa05cc0b901de03b205cc0b901db057406640b98172057400e8a688173057400e8a55032e03b405b85ab19d60db400e859d14a25a9c094818703562964a31894328163b0c05c41aba7c60b4c52981a382262b5a0c3cec3158d04a62b19443142a3b0ca1b40ed803a06ac0cb812906960db405b859d01da03e40d18747127226544708187149d06ae3688c8c834716ac6758a15052e177c35981f51a4d04a60948c3281db16ac675836d003a66b49f1949d0e8e0ee4a7489f301d9065ed2880b682ef0e9436b41618b5e655a076c01d0b3a30cc61b8c2d06c663ca06ac0fd024600e401b82e4816f03240ae816101da02dc4b6801d01aa294453282c514a651d46c58a691d2a293a06ac0d502c3057405b9a97016e0584424820882c30024076896d003a29a45328a6707a20dc4ac240ed82ba02dc0768851003a0584741812d0db2555cbf899db2e4a01645264161803a192c5288a69020f5a9c52940ed87fa02de05b80c982ba031a05bc15d003a298c06480b7020e0354421896d003a05840769475108661240bb859f0502308c1368ee482ef51d44219849182a07ac136839282c312a41eb40d592da007406a8a66820f02dc064812d12da007442397f12ff6287c36b95c30e824fdc06a8107074a211c52889b914a619e49f782810d1a07ac8f74107803a299a06ac555003a376c52840c98192057400e8a628193057400480b70192210c1eb40c9819200244b685550a0200742ce85b314ca299c083874d069e20a4aa98a5b132a267c2eb8949125611342e19463315a13542708a5907c629742b495e50816132c1b2842126b5032605b8847041102de0ae80c7016e25b4064815d003a29a400e8a63019a007406a8a5101da167cb388fc48253119460940d5819a0354094878d0fa200742ce816115d25d243a9838b184d0586616859f187d04a61ce8ec302170f54074c15306d9035600e859d01aa30b460d94cb124e568a06acae909d21d4c9858c12819b007453240c982ba00745348133016e25b42aa8501003a16742d987d114ca26e4531878d0192294c1c593fb2d765614ba489a71352060c26a84e109ce2964498893314ba296c2b49a152696102c226996b0b762934af29929335e2c7cb0a97510a8a1954ad240c9803a298c00e8465149e0e7412c40b782ba02dc063c01d14a902de0ae80b712da155400e8a5114d258dcb538a6702ea294a05bc01d2e1215ac4b68555003a02dc426886d2fa21e2c367801d0b3a05744dc8a5314c60e6c1c58a5b09ce5aea05bc01d0d9e0574004896d003a167405b8a6714c6031c52c94631282505c9fd95a314a63b0c73040c7803a05742aa834f1052296c00480c714f6294a063c40b0b7615ac089879933ae594c2a88a4f149a09c475f40b9a6ba312a05bc15d0012007452e8a6309c256b44a0941727f6289c5298ec30f6501de07e861c803b007400880e5159d01be5a980b68077138cba740358882152caa1401d80de00d401d80770022))) (q (ReplayFast.packedGroup 6 0xb8ca3a801d10f50b8e633815d1b890a262b280d70bca0d9c3ea427d9e6e29140a1d475028509260af8b8683430d741a283511755062612487a302261594a3485ad0a0609f43148625033e06840cc86210b7e16f42c19a830a660a2429087c501f20b8c4018f011e9239dc79e82b903110b8e4078153076e3ef2144c7ff10121cbc64d427d82261e8c2ed9469061662cca4e42498f46176c2ec817502261594a348503087a092418597c5320e154420a8c810bba15942d685032d06349c1f99a770a3e1fd407c9460849318a40cf97b10dba5f0472e41ed83da49a493786ff24e107b60f687090e0649da0f6c6db24d5070e98887070e1a4c6a0d8c7050e1e4c5a0bac5ad02264d320a5c1ff1f8e14348074107842e082c862850d23b1031e5da8345172101fe03f8107018e02dc3718175339606c419d8e610296360cb8441b1818e02dc2b2807f020e1b8cce5947527e606c405b843d28d21f54c598d8f06ba685a0bac07f28ea041c36740c780fe51d45258a37018e05d4518839d04b2379a0bac1c3020e01fc0ba80cc83870e3c3e8810700fe55f44d39485038625b4a348a33308e04d451641c3871e55f44d689492b5a165c3c687d1020e031c03f9653145a28ec09a974907e2291419d884f03d905fe13686c303d6568c1c794ba820f01fcd4e815321d9031e063839f020e1b8c03f410784b22732063c107146e01fca3a86cf02ea03344b28107018e09244278a4504ee3b0c31d8e6102fe568c36189ab145a070c4ba85af33120a22124c0c707ad07b651d84b309c628fc1938a3c83930e74be14107818e0f5c05b807f339651d4083839d0363213c367815d0361041e03f884f016e159403f94690b5a33ac08999cb018e527407c9a9b0bfa363cb848965019a0d2c49f816d0c7645aa063c07f017700244698175125a054c4b29715019901fe03f801b149102e6111927a816b082c8eb407f8fbe1a5c03f408b8e3a0f5a03fc0b900121f7c03f8a1f293e022a03fc0b9001201fc4b680b701761b3c3258a470e9a5e3c51b9565069a02d44d340bb8172002403f896d0fbe02dc3678a450176214c06683d30e9a0dc4bc840bb80fe02dc05c86cf022625b42aa87990ad6509407380bb0e8e1f14063827d03d9031e51795452f560ec4089942501fa00241e880f3073a4c64c43810703920b8c2158cc881771f340d98f67069a1a6c5da40b9849202e403f896d0aaa02dc2cd80c714661b3cb29875706be06cccc780e7133e50744a4892b019a56b4c5680bb04ab107451d40c7849202e403f80b70c96031a124c7df04920e8433f424980fe25b42aa87df016e28cc367875706be09240d9899501ce505ca0e8853019a5ff4ab242498eae0d7ccdb8346836b5d1c0a4d7bb1a4d01fea8587df06da43b40a4807f036a1f7c1b681792dde219401f8c30836b1f7c1b690ed029206d403fc07f0fbe006c12a80b9113a092212ac35f069a2e120dac7df06da06d4ba38d271d865eea0dac14900fe1f7c1b6801b0172140c089856507ae0f4476195eb0e4e0dc4c438e5d148206d45ac8b6516aa09545b4431f841e4792063c0cd14662594367835f018d03ceba380f31a4d09fe693974701225eec0fc92bb0dce63c20a4c07f0fbe0db4c5240c78e9e0c7ca97407f8f32031c42893e700fe158c7ae97250fbe3a141b688db0051031e4fa87df2e86031c00d8a2d148a044c19a97430ac61e64281859b0d360d3c3a3827f06be648c1b0899f1292518c5ec9529029109fe5cb8b6b04fe0ce21a7c3350d365d0c2b187990f8a18b41a7835f14960d862cd99b3132a505c9fa8e60869f2e5c5b593f50d8626ac4ba8388829328ccc91899501921b3c0a48a3e868f663c600433997222e5c34d9572866b1f7c1b68ec2839b0e9c33f417f986a07345a1417782fe05dc5cc43018d8613a4a0c42ffacc20b5c66742ed8b5669da16ccb831faa2e4216bcac709d22e72159cb9916be2eb2158caf515f6347c59342939302517c149429da1ca0ac4159829d216d0b5652380b71651061e0c380b714650b2651e801d161103b60768a7c858f28d400e8ac4802336440088ba8858b291c00e8b28830f290c0c38ad8836329945318a2d149e29543c680b70b3a0e3c3e8930b2e92135427084e714b2297452d81b12a650a9e534801114950a3e52580b716590a2652286c3020e3ad4a8384d5019228ec0d8953a8387070c142c4e714790a0e522815d164d09fe9fe93f484fb0e74aa74247848e2caa13ac653337109c63a687e280f301e4207411180ea044212ed3eb0b6a06ca12ad84f3345092652386cf1cc228cc3c6874f331e2654a0b9633334a2d0a104c2e501be0b7a0f6ca2d1486292c5228a310b364fd44d696531292518c51d41cd872232ba0e5c319030a508c1ca8283299a26a20e4d41d2a8a00dc3cc81130ad63bec79d80871f1a0b3c0da41c3948a0e6451841b1b42a62dc9a541ab8a76649a0d1c1412059065e65e96bc830f171c1a38aae830705dc1c78b6c82ff05dc5b6838f175105de0bb8387072a2eea0bbcb6f07162e02083c107148904a64948b8481db03b454b410784e228c2077c6cf17f503b61388b26819b291c0a58b288193138451f40c1958a057451a4059852a285201dc2e505c20b3cd2f401b820e016400e815d0192030400d80ef01da00ec528969314a5) (q (ReplayFast.packedGroup 6 0x440699ab511a6020c0148b9917062d5c755815b02da09dc0f58ced2241020e0418b90805301fc00880d3356a234c0148b850d3e2d62014c34f00fe00440878e3501a60bbcd5a88d3280600dc9fd89a728164d7408a8b9502b621340144115a7f6269ca42838b068a0a04094832f025e07ac48d4011869e500ca1b8e35006e35540878011177630045cb82811d56056c13681eb19da4742069d40300fe50dc52280a901a6303c08a8b99173a0b5c5d3855b0d360d2208ac34f06da11dca018e35006e043c755815b284633b44d3940b124667d45dc40d3869e500c71a8037021e01fc4b681050aaa165c06e96af1d5605441b886c3016605fc5d68b9909d259da054c34f148a005403f80a9174a2e0c16b8eab0ee209b436197cb12da13045d340a9946e291400a93fb134e26b4a05894926ba02a45ea8b9309d23d64063d5ad12d902a61a784a9148a01fc0548115172a16642cb884d17163e2c4b640a98ee25f2c263896c81070d3c0878979074633b45da8eab1c6a500c563829b050250dccfc836d02a635b41778e2a802b0d3c03f80150152020c4b68f5901a62ed45638b91018e056c1c593fb050209545bd40d3869e02a400a878d00fe034c0bb8b990306056c1a2857107e22db20bbc34f0f1a157403f831302ee08945d6815b07164fec1a2828116e609564d381eb1a6105de1a78313103615c42b78129175a6af40ad817682530d14d2040d3810625b47ac8a32810702a400a878d00fe165c0c18a45010604540948bad056608943a683191772034c5ac41298f1a1f441c59749147502a600a881b0f4e043c03f800b015225b42cb811501061d4c1b08ac6822b2e0c5c28b890fa20e2c16c40a9869e003c006856501fe4d341fb8125123e16b435b82b1015213fc01c885320c9020e2ae85970ea62ba41598b9d0626595200ac10f00fe045400a96a5002230045ec800b172e0c4c11285950b2e0d5a005c00b021e64a404140158f4e043c03f95f3025264a407e801482530d3c087962d0b024d344b683a702ae57cc1b6800f001a1e9c03f829102521e0c17f80e7054a247c4694115869e01fc08a82552d4a00445dd8c0117b22e5c18983450502056ca338225170226142b8856f03d617ba12ac7a7021e57cc1d3836d27ca055cb578129052209541b2c56506030d3c0d74255869e04143c182a5123e05e208ac009347a0d3c7ac896d0b2e0024087807f2d4a00446008bd90c7208940ad8d5906322e043a3874d16d209b42278c07301e2fac08a869501ee53fc21b4115821e57cc03f94250246049c03d82ef0aca25b42cb81152b5a25044a2941712660c0412a80d314950c065d28bb727f6301212ac07f2d4a09540088d7d172d09562cb818327f635f45c2411589aa0ac408a85af2515034e1a7810f335e01fc3c6881b001251a4c94896d2922060c180815b02ee034c51b874704a9060e1a7807f10362e645638b9d02b61f440c1974886030d3c00494913252043ccd7807f0f1a206c2ae815b02ee0d945d68b6f06022ed21b2c0e700125244a34896d021e66bc2ae93fb066a269c324851107c6135415885af022a582422b9593093504560648a4481a70d3c087992902b633b4cd7812305ca01d4177938b07ae30c44278801146e0cd426a82b11fa21bac00f845701a6045212ac5970f1e15749fd8335134e26a43248933315a09543d543618aba57bc4c2941727f628da1afc7a924f10d461a88aa886bb0d741e483cb25710d7692783c7247d0d4e10f914886a337d4ccf9030869f26d4648801d13ad0d1e0968f52839f073c84e91e5041a49ea19dc459270e126219cc7731c9a0b9219ac55d2fd90c9e3c6948e85f70e4430b957c85c721242bb42898b36616201dc1010aca148ca2182e5007660349c7427d8f1e51920d8c1b10385081e10c82032402481c3d491f0839f42740ff8219244505d6218843b0aa1017e02f83ad039d050e6dc80e517b5017e3d0805f1e6e050c089987302ea15941a98eef039f51d47e141758fa667840c494690b5a16f437982fb27d9017e0e7883f0aca3cdc0c4827d02861f4ca3a817528d216b42818ded0b7a044c79282890826017c193882f0dda12f4261859327da081c07182e2840f16f428187d30b5a164c41f946901f23584c1b809b26ee62ccd3b85d5286651a42d6849f100610f419a80e506725cbc19d84e9175a21c41bb8206867703945a498d9040d0ce6463932d067213a431c83bd26010ce60728bad067a2e2219ad72f066a081c0d08b87069634ba19ac33509d23654681838d18c50cd66cb98d718c90c9e0e782891e6e140c2b28ded02ea062420983270fa616b42de949d01f2007c268983708be164c04d833534ee582ca3a81750a0615946f6828908263cdc0c481cf064e527407c801f306e16f43e985ad08be164c04d833506ce205a19ac7770eca1fec23085e4864f05d428185651bda104c3e981890b5a3cdc26484c5163a5d4404a98f10a4222a43b287fb0d26179202fc83b075a017c4b442e3a6ee1482144c5030aca37b40c484170b7a1e8499395ea839f3cdc0c487d328ea16b428185651bda1e842de93db2a2e0a2434586e5039e043463f41cf8fa616b43d095171e6e140c2b2818928ea035c0e782890b7a0b8c2ac81132ca63cea171c5ad102a1f54b0b427d9e6e050ca3a827d01ca) (ReplayFast.packedGroup 6 0x174c6fd85d12f7202eca7f942111a62044427807f12ca09641ce81a701da0d8205ec20d23b902ee004892d0176054c9bf96ef275205ec0bc995b2e4a21940cb80bd025225b20b6c0090ff2202440688952e2200346738e3682a709244b280bb125a054c18880c114a5054e0a9892d049225940b69162854b28d41408a368177092405d4291894202ba134d88733d2203a124ce9d1326092400482a5125a32ac9d48291089e0aac1348450854b00241cf845713990926496800908a64dfcb77817b02f2656cb9288651a9e1754007896d052e04a6094867d054a092471382af040234ca229c4531f0e115e1d18e9c88a7054c389445194fa0074517444f807a564c226d5f1011e4da208fd5932356023c08f81508877038c25d829088736094585821b21f24b9c28692f685f704d417d434f8d1a0e2a0b0c34f02c110de1a796e080cb0d3c0324397869e0e5a21ac34f0a4d08ce1a78232849f0d3c127416f869e05ba1f3c34f07cd10c61a7894e885f0d3c4af43e1869e0f82215c34f1e5510a61a7847e88430d3c4f2441b869e195a20bc34f1e3d103e1a78d6a88170d3c4094409869e399a1d5c34f07550ff61a7944e87ef0d3c48f43c5869e0f121f8c34f1e71040e1a7810287df0d3cc7c43df869e559a1eec34f1f090f4e1a784b8879f0d3c6a343cb869e596a1e4c34f294d0f1e1a799a086b70d3c1ad43bd869e61c21dbc34f307d045e1a7811687630d3c3f643a7869e56921d0c34f2ea104661a7811887370d3c3304399869e55021cac34f2a010e4e1a7942e87230d3c9f7438f869e51e21c6c34f28910e2e1a785e4803f0d3c00f4389869636b21c1c0af07ad09c62d0827086fb49dc816822324a1068e0d1925086ef21241dc436983fe60f21afd26f06be48fa1b0c34906c24774106924c86c30d841069197037e129a1b0d1d3037e46221a4d23f069249ba0dbc361036e22c40dd821925990d861b091c703a246b21b0c219040646321abd26f249a088c8144349837e467a1a2c27703d90cb65d1834b1af10c2612584a285ff36c46da8dbb09be371216cc0e518110b5e16b8e571dfa0ab476d42d785ae329473842d7853e0ae4773429d8ad61f1212ac25520860ab48194255853e0ae481c410b9d8a548c71f40d78b5619a4b6a8524815f0db41a7810b04aa217c2ea804300124c8c16c82ff053a12a406b815305ae221c68e983b015e10f44b6832d061202dc5ef869d17f90cb63a983451a6509561b6832d12da0bfc14e80090216549406b8255015a04a467d86e3158e1a745cf80b71b0d09561b6815305fe0a74254810b00120b9c9b882552e0a34e41a2c2032e3509561b680090216035ca92829d05fe0cb44b6812919f6054c25481231ada0954189836d1d3a0e8c066432d85fe002408595251a9e0db2094c32d1a6604a42868d34865b080c107982685b3042c0048179001e05ec2ea83dd32b60bfc14e84a901ae219414b8cdb05b234e2184cddd0d3a37aa17fc34f02164e74d33800d3542003c48f42ef85b20bbc150830921890bbe6a0900685b3348c101820f0542407216bc43d194d0a9e66d82a5054209220e6c1cd054e4a2415792d48567002467942a7839a0aec15092ac854b48bc81b820123d50a76254810b01ae03a496b829d263a4e749b9910d05424aba14ec2bb0546443468e92ae84ab411410d92448493348c86641cda21643a415190f0839738cc9178213206d042e08584a8835f14642d8410b8396042c0d780d700120db450d8153052e4ddc3a1880f0b5a39045f7918105762d020e5c10b035e37ec2ef8a1b0811042e00481af0396300c0e6810a84435ed470b41cd873a552a0e5c0d711ad06be06b81af11ae06bc06b800922462d04bf082a3054246045f78e4127a60db404780930fee2ec47258e6d040639420d7c10b035e035c1e7836d10161fdc11082550396073468c8122839b38cc0e690c0839708849bd8e39196a072c1244255a6f6393c72882ab0493164c04d8d61074607ca110c2491c72095414e8221207e407a14ed22f053e48fa12ac2131985092666282aa839b0a8488a41cb9c9e503470241af895638e406b8183915638ec1968c9320860ab47f04177a29e45ec151915a81af002435b81530ff22034404892d02ee1a1cb9f993f26f6225435a804d1906035c66041778d6e05fc40481532d2e24b40048177125a02b40ad417f80121944d25966682ef62cc161415b999a38aa097d1dd20263dec10b821b0426480490c912d00121fca094d213201d04562cd855d06f9034e2df859281530a7435d4083a48a47e410192d680e701cc0728c2a80e7092459f4029892a0bb200ac4d7095a354c0be4011874a0962005c07f0022002c00a8bb5158e2ff45c89693022a2ffcaf98c00802b004403f8029176e2e6400a834f0ad2043ccd781af16b20e9c4c981cb177500a60058011021e00a40418073172e2e4c05493fb0aba66bc6ae89a880e70d3c03f8011001600a4041810f022a301400a83130ad266bc09381af11a650dc1b883a300e5020eaf981cc80e72e5c5c08b691d2667ca005c34f00fe002c0ad810f19da01fc0058009010666bc9a982ef00e5020e00880150589004600887712f9625b42cb8029146e29141a78d55028e3aac524834d0d361714153402980fe28d2008c34f280638d401b810f00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2bec05b8a3a8b7367a441e45b599ee10021f3d2e307ce4aca2d9c2cf3165169651e8a5b02ba2c22209c41301961332064c0c91485167e7968f2f27a11676580836314751636141869b048d00560fc85d30bbe00522bcd04f0dfa41422bbc0cd12ca18ec1414575815a029c24b808f264a1fc43bc45638c0a535a2adcff51491156644d987c8aa7402480f81ff207914ce0ff902881634e34cf480b08a5f368cc73452788222e1a11cc239248d145628a8dc28a4b1ea40664521a6c2147e0069666836b621c0da40b9a4aa02e4818451d803a34fa28ccd71170d14560e796c506a111d623a8a51155e00745194475955e0574519445d8d2a11d2208c0e514650f9e3d492de878f1174281856130e610443ce83e7078e15d2232c70308c911ce2e9847284bf0e7412f41bb837642ba264c31d0991002e00e800a8a1f1d0c7e040ab807e02aa285c73f07150fee20c83fa8a0b2dd4141440b8012102a279c7af146913c619f990289cf001c272c4e503fe083476744e59d7e080c78744e198624df469344d18bb617447ed44cb986262e4b4144c7859e62e202ecd6300b9087e10f8e4f1cd6086472d421f898e084410f8ece898f3c3c10a8ebe89733a3c74887e11d0d0ec65248a47149609c44b643ab81c60b82153c01d16b50176046805d003d0a461b6822190161ffc40482ef0442699c00680092a4a313cd508073273a4dcc1b382a707564dec14842ef86da0884d33800d0012313c039939d10124dcc17782a6844308841b684c734ce003454f8695354201cc9ce87ff07560ec40ec93e109720a0a1d8c4c734ce6a8401c83b103c9131ed33800d05de699c0068009313e07e2177c1f303f2089c26342218d2a08840048c4f00e64e74304937305dd1326072830f1749131e4059a67001a4aec00780090d225acc6b2804d06ce04ec4c98e9c8763202c3ff9a67001a1a54d50875f07560ec4348822d015e0d9a262c5e90bed130e7658ecd0b25115e80d820320dd0886d33800d0012313c25f8cdb25760884261845706da202cc5544c39c2a325c77c43ab8756199437b872e89834da47e144bf90120db222bc0092a4a313c2c0858f2236115c404993f0a2a226c359849b0e5601cc0048c2e88af0d9cd33800f001a12fc0f9813b08ae0db225fc009189e336a1a7c61b069d11e620d88a68343068423c834b067e2e1a189c31d06260fca22fc45f01590fce6c0801d173507f6575801d147105b66e3801d178d056e255829b02b6564c0568ca7012250fc17683f32245056e0fe8a0302b638cc0b6836c84ab4aec2c941fd853e0ae412a88ab042a07f4956889123d912f640794c30b5a390212ac29f0572095491944bb89760ae414f8ee8897739cc1518e5485af3bfc1568e588053285416b88ab005264fc04e809104aa3964672836d142900a6255829b2fea329c01480ac84ab084c12a44b9897212ec91f922f0542437225dc4bb097a0a8486f86fd21b512f691e86fd248112ee91886fd245912e625c87010e16440c95382a1259d12e6c4c84b905424404382910889734a9438292aa896f1d0c3ee44b58ad64fc2259c71d2b4e2152258c845078910c638d8727086102fe05f82d6888b186c22286ee88fb122c23e44afa50e456c15692ca89530bfc07281ec894b002460144a381f2007a12ec5a104b901ce00480730952697223fc5a127d501ce254847f028e01ca0f0c89504960034b3381e088ff11fc00e84a3001212a45c34073801201ca251c3bb06cd11fe0048a5088f32e140728d2e832f11e40cb925903fe48320cbc219032d11e697091fb0406491a1acc63506b111de3028faa841f03a41e841ed83da2f9426f8bd083db13a42708bce838734cc93c820f205d06c60f681b10e16070a239c5d908b20e9a235c0e5003a37221acc35917560d345e44469a48e411c10091fa88cf21541a8438986c60e221acc359067e2ee2232c5ed083a183ccbd4463a0763f5c1579072876f0edc3974345868a2f12230c907135a208a22fd59300d6329c2d5932488a70b44167810688a30f742d2444f8b1616142c8808f27a210e6a69812284c361bc1304361a15220bc850428385060c6618c8a63068b0074593431986222f145a5800b17e90c460728a4484930ff43e241c9800e07240ff81fd1cb5072675f82051c9d07160e2901d03fe401a0e2c217041647420d4c1a9042e07fc7a741a99ea2082c7bb41a7a5721ea49784197841a475a05ec17b017a49ba0bdc1ff043248620a5c4390296085c10c905b20da14347e94107987a041cc128b0b0402432c28691fc829719f41119826820f041c0a5982682a70d7c0a9820d332a3ff491b4153a3c6474c3d491dc81db054c07697c302f602ec618803f2f6e1824a7f8129abe24da2076c17b0176065cbd486091022210c0768153077204a20cbc96501da054c3448123008605f42ff8f6c82a705ec46980bb07a2065c427984901da4dfc05d8153034e17442e985ff038a4df46fd83a3002602340d482630dde25940568f6d348a0af20e2c3a3300e02ec6188d2126f6071c12988ad12ca033427d8319068a2b1a0d3c17d2f6e005400681c51861054e9ce860902a5065e05d83d681db03b40bdc60502fa010c0a9d7a9024504a605d83d081db02ec07686092f6e04a2076c0bb01da04a661881c907a103b69be80132f6e) (ReplayFast.packedGroup 6 0x1c17b832b047a01441318cf0806300ac12080091d7e3b3c27382230742383a015c24107120b4400483830056001c23284e500a2059cb9481ff2f56075c7218f051e163b7c7168e8700620f6406c8089064a08ba232c24100120c14015c383048200ac1c4860905c615042a185370742063410c8e2109da5eacbd4844103ae114e856862a87130e241d082410012151427398fd2e510e86171970487130e241d0418d801206321fdce190fc2388a1c4c24108a60e241fd824088a7388c1fdc02b02150e86281896c8713380c2868e1c8483090401c808102f1090612083838a8a4d52171c5410a6e0b8c1c193a9274217fc040844687070b8c2c385070a8215ec29b84a12cce5bbc01c844707360e0c353836c85c7161c2a0857b0a6e0b8c250860507120e84223438980120e0e30282f7000e13b432a88fc85c70b8c24780090eb6139a182c2f7000d06f62a185450616388c70a8e131c1206f470f42f785ee38640ff8e0e85ef082c1008ebe85c7150429b84432f561102120c04319cd033e0678bcc82df140cc43971102de3f020b4c19530dd00be017872b0e4e1c740b482e3042e1414900824124090b8e01791db23ba09048f04169805e082c100850524a20904926412f825e082c100924c82cb05940b3816923150ad62a982b505763f3a15fce010402085c8fe40b5860a02d2156c00908a65a0a154c2170416474a134d0130a664132104c20903fe413438290508413405c382901283c311a41829022819f383c1088e048117022c3df821d042e44e2045d01f207a08447f040758b9e082406f8029942a11d2010c0750d0e00a435c8605015a022c35b884906da226c01085b12f62621c7e088952e2200345e680cf0995008601486b7015a01d434386b90df61814301808b10921c7439586010bf20db46f78fe90042148c23a40218bce0a6c6418021057e0ab481a8213245100860109137229a085c7ef402182d20aa439c916f22d2459c7f1860f083a00bc23788ff0042078431f424188de11920f0c74f0d8e2ce2045c08b00520db2045c0750d0e00a435c8605217900a6014838300ea1a1c01486b50bf25cfc3f380af015a21347f4808b0aee2fcc0bfc3a3310d022e2fc868707a22fc4c638d56805301d434381f901360274006884f292200240399099101a02ecb3382691d3a0e740f084a50c9e0bdc01484bb19c901d603a808b02fe5242045c2410c0a1ae4342817f011601d4056869507ae0f44171872710a21cac1b8838907564e3c282855b07f64134824841d15f5156e00d84e28a0b47fc677924a89c7138c51e43ab99ee0e8604097a887130dc426589930712006c2e28599074213642829a85147d0e861d0834d03d6156c80843a197725c8c5db8bbb07421f8a1c4c3890755141600d85c509c7138c51d44cb848e10fe1a68363146d0fee52f83ab97f22ecc5fb8bfb17b6613cc2e43a1b416154a120c43f02ff05fc05680e90e25022e03a80ad0e3a022c0bf87128117022c03a414fad065b7c02380430277041c4b6407f812a0e841d5813a80eb5a5c3f380af015a5a0c302838b0d0a56dc35b8351109a1fec40080ed04820a0c0a7843d12da56fc1e880cd020e010c26580f707f65eac0eb80750102007c15884ff08c20254c288263077201fc57d8cdf0c724c4a230c4611e123c1c9c343fb8d6e213406680ed087a5a5c3f3860507161a14adb88010d2a058c0d583fb31ce15a4cd79a153036152400f84fb012a4e1a1fdd5bf12da5ae427f85a50b860f941fd4241815e1adc056884306a1053e35b95f3050602bc2df87e72d2e02b4b418605071656dc1eb83d11002264c1d1826d029e009c75f8ad2829f0a0c13686850b7e0904003900523c24e1c0a0814f30a21412120c5bf0416383c81693870482053c7dc45c5975e0d345f045b79d623b540ff8f148b47150425b41c1884a0702280c5430a8e12da230c461270e3b240ff8ea888c3001c0ff8ec688731e8ccd4862a876b07f47e14109876a213401f86bd09aa0a0c30295b70b8e1fc4241810903da05162dd84cd0a8215d2084c483076a25b4280837109aa02dc2d181451b3e36ac6bc8daf18b213346ec9659021216dc2028460828b120c099c34b026602842e483dd009a049c0738145112e505c56293fb16590c1610b81ff20190b962e280e92d060b943fd843910a20c142eb8dbd2bfa125c24a855982025f620eac1d513d50c162e2843910a20b9430087fb01d20724b418e5d0f061dfc2ac873d092e4f4418245d78b8a03a472e968303920b943fd84390bae21442ee80ad0ed210222eec6012daa57d49dc889a8baf03a42e281c92d0639742c0859127a210fc24a97d8887f02b4b41443981d25a0c2e282e50ff655d434185c7039239749e896830ff61adc2478de3092a171c21f97d91b820a0c3dd9735040b1c3c381820485cb1714074968305ca072472e8a090aea03a4b418a090b8a0b942e381c91cba10e43f886af2b1510e62e385d727a24c9421c45d787a220acc5a4205a262081492844b78b8e4e1c3bc86b50fe24ee2102c20522890b962e280e92d0602b43528495092e213c42481c91cba175c17282df096e4f422ebc0ad08ea255417690188b9f0b944aa84748b8f200424b86b68b8b03a469340a386c6028a08cd6af086e04622cec59d09d22cac1b18a428b87)) (q (ReplayFast.packedGroup 6 0x264b884241836a08be44882e4844b0244abc41b581d2349cba381b51bf6177c761871e84270bb465341cd844a07320e1c291038601ca07fc0ff0aca04420e1c2130566070a0fdc1fb0dee5a3a112c22f040634e20bbc00934ee409a05dc0bb06d9051e19e9404808b1324072814706320b1451a878f02ee01143e49465044a26142b8856f11c228dc152833d066501160a3831910b621640728a3502ee0b142ae810f0ad20114a448a3701ce0cf4b30896d0b5a356c9a687471ade13bc7ec40458aba1324072810f146a05dca448a3701ce011419e96611ade25b427783ed079a23cc164417786e621ca07fc0ff0945056e158815b053e05da11ec7272c690386093811301c102fe0398009017d084e0e68213043608be1208e4483870a440398cdb045e070a0e5c1cb0555084e11e8fca837b12ec16b8edc819f06f45ad80cf05b1060603984ff056212ba074c0e906cd03665c682130436085c10092f9244601cc148931d0302010c7d380d88303086c10b92f900120a4498e80730402488c0c085d533de4abc15192d68427115c837821920aa0024039829120e6084c0c085d533de40ec1519044842701cc0218fa708c508461088215043245ba108d2f5042245fa0e5c1cb31263254719821b054260a20e5c213042a410414f81ca8483090415d82a12465090687082a321a5070e0e182bb1a46431211ec23d20720a84821423d85760abc819422f852201cc11782411a46080c11e906c84830a4411780731a663f1c11ec2bb19b508be039820104360a6c910822f219a4c842ea8cdb054616cc8f5422f857647d210ec1b1050506f665d80e516c1064e2b58274831b1a1cb41406380c60184d5598ae82d71afc49d415d91be208a0a8c5bd0c0212c43bc411d81520b7423a40759ad228ba02cc07500b211d208ac54f1b9d03e61c6974b071e20d201aca49006a292a034d37b00d103c604895930b9d036e16f847481b34abc157910c819f0a9c65d40a981524392055cd450f8d02660678bcd042e0874727405b869a28da01ac15f0f9a03941dd82c12f16016c51a837f3026269c4d79485281623d401a841106aa6864cce8a37054a080c197407984d6248201ac5a701ca28d4c0989ad1292269c324837f0b3600d452383171f4100d6ad684d50aaa043c07283bb103615aca1299712b720c0407380fd0a2614443a383e3006a054411983b30b1e68542098a3b2ea628fa01ac4d501ca0eec21b8057147e0324ba982830f922d8c01a405b81ca1f343ef83bb103628dc1a1837900b614b4a85896d0aaa687c523856b283a55143cc830101ce03f40338417075206cc51f89210e8e375c25a8c0b135218b442b890328de550c3e4405b81ca28dc1bc8343021e1f341dd8411022a291c2b5941d2a8a1e64073830d006e6004202854100b610844b6892101f2105c00f8a3f027214a46eb8151147a269c059808d013216aca05956d0b26667426a869510d10146c0a8326806300c44ea815d136500c64db89d5003a26ca015c02b26fe00c42a298fc80630144018803381020792018c02b2a4a002405585430a8a0144167830b273a00c433380f11bd212e4019869b0fc21d8456340338056549400480331d9d01460188503005656fc2a0853703b2075c1ed8449090e5494004808900a24e741fd8e20806300c40048240806300c403c802b0a065d5c9ce983080f301e42a08537089200ac040937e80f300c412082db0056140cadf8489090e0222018c03100f200aca9282cf09ce00aca92875b01130144044818c80f3036c03c8503005656fc2a085430a6e121c224937f01b2075c276988709d618aa06dc0db01e300ac9bf80d90caa13b206dc50900f200ac02385430a8a170427397bb26fe10b40c981c72a9d0366281800709ce100c17b40ab9d763bb428182190156100c77c40798a12141c14c8031806200ac02385032b7e14242a1853726fe03642738051006608647768edf1c3212240488f07003e1c3408e80790cce076456382eb1d0d0366015937f0a0656fc2a085370806121c17b800709da1954040844881573bb410b8e14806700ac9bf80470a0656fc30585070a12150c29b8ef91dc6139c0288e210912024400f811d00f2199c0ec834f1d1e03c40b54031805600c49bf81ad2a4a0a6c20c85031dae3aec75b8ecf0e72100c17b800709da183432a8ecb0f5217ac322939f0eb100c6015937f0d2a011c28195bf0c16141c28485430a6e139c0288e0f09120244763801f023a01e433381d9069e5a2c7c08ed2805700c40158241001200cc2b180511c32022671082191c1d00ce2a18537048200ac16d80330f8a15042208447001200c417b8007059e0b8c0b981d7037a014422984ec80a301442f98ebe80a3085c1118ece806700ac02185450bfe66bc0be40318482002417180312e0a139a018c02b0ac6090416782db0012141c0188f051e2e3afc76f83d90bea1ce402897ab00660e6c0ec8df71e2619dc7438fdd01b501462a0853700a100c62a08537006201465928440806300ac2b18241059e0b8c2a085430a8a14dcbd594530066199c0ec84432e7e02ac003826303fe3adc7698e7d2d1638a4195824519e100ae2a2935504820e24168802b00623adc0048ebf0c120b8c2a085430a8a14dcbd497ab03ae110473e830b2d1642b4769862b09da) (q (ReplayFast.packedGroup 6 0xa3cb31809f00565f9ccd7409faba2042426a84fd02ba1af47b94005812a09641b88695000a212404f817f048e0334062896d04e2038a062c8950136008428185ab296a6b742ac83e90a924eda04fc021000a1aac38e872710920254026825901d25a0c06297a903ae027c2d58101296a6b743b4952b0a9a18ac204409f9092027a062c25914ee027e1b8869501ad001604a804d000e00840748283000a03f40808dc105be58d4302817d1eaa11dc61e8677013e0314093852f2a3e044c0c58246824f09a46fe8e068227547c06640c58042001c02680950506001407e81011b820b7cb1a860502fa11dc0748c3d1eaa19dc04f862d0226042cb5c8e01024e108c062412783523e0a085c4870b69027e0d6829b01d20eec03397ab0102075c04f938b02ca17ac06286390c5e044c0858739038a48a2089c20904021c1410b9204821738041ec893b11b20ca42a982a9246d031657f818b16010016359804d0506025412c80e9000e0b740918005007258d4302817d00ce5eac0408f59048e033442983a5013e18e457d801b1cc2166c51b993b20fd027e0978268812b09641b8804d000e0084423884d10a20a0c2b5997134a2368c08982dd05c2500ca12941d024660aca958339072600e4b1a817d08ee15242a6808107ee4e2c04a83b9013e0314059810b025204cc4b6411390a2213402680e902264e740c69574822703f40109a5112da65c42b5885105062134423825906e2001c16f96350c0a05f423b8111003e049c2a6854f0226043c9dd87c50772076413180c50166042c0948133816e1b3cd608791174104a656287911659049e074804d10a2213400382df2c6a0c1461c84771eaa0084d28856b0506211c12c8371335e4cfc9c597ab03ae1f149c2854b0f160254245878902160b2c4c9800b19be09b48f0902d04164942085c96d048e042c2aa812905121b3a085d88d15f62b142ab810b16922fec5d9819d17c9042e4b38b2c812b1a1424d938709fa025448c404d804203a424a84970906123c448810b05ca00fcb6286052e5215644b6844f009a211c4268851050615ac1238f5502761684341846107ba0324cd78127267e006c6cf939d2f5612d4099404d91220b9401084972d8a001c22784950ab200fc241804d05c21fecc3e873d08a10136448810b05ca5b140108497019a12542ac896d04b20dc4073804d1092213c123993d01c71b3c596404d9122042c17296c500425ca424a84970ab203a4141814501c614e42a4812b335e0134bd581091e19051601084971122042c17296c5050612542ac80e90a8a00ac0b1804d02125eac785413babe20512094c4e90b85042609d80cc809b224408582e52e525b14cd78021091e125c14180cd089e12542ac848301d204a43f8804d02565eac084813b8c72170a094c59d08c23d52084c89102160b94b9496c5335e008424b8007089e1814280848f050600fcaf884950ab2096424188430fe201342cf84c3025607fc38381d724360c2c084410b8042125c083ca09089e04a2071c03f0c0a15d206bc96d051e0b541d8827100362caa008c01110a24dac00380e912da012c3ad814b2b7e4dfc9c58f991c91012e1679960801f1c9c38e98df0811001e00380e30022003c01f808f12b6007a003c00f0022008406b84c7092e622424a860501d225b44488007009612dc4248106809716f40834007800e012c0ff810a820f004401080d7001e224426384973112123c241803f2e521814074813b020e213442884770a020a0c7aa93bb0d06118402681ed0f8a02dc0ec97ab029e57c4131414f99be16dcc188d1682770084007848f0906004430285bb0276661c266871d0b4504ee01f95f0820f003c008802101ae131c24b988912da00fc34a80e92be2041c1e89369019a0dc41238271051d041e0078011007e0084263849709061fc422840b58902121c9db8bb100565742007c00f041d00be05a8468801f0044263802f002200840078801098e1a9c3f8993f112a2fc422d997f2e2201342a48126805f003c40080110042035c074814f2cce00bc09d82ad12d900be008802101ae03a40078801029e599c07694b5020d003e008802101ae003c0178491296a00449bf82cf020f57949c540b5816a0782017c0110042003c09d82cf01ae1814074896d020e1a1cb1a802f07161c740b7868717e2621c0cf826082df0a6400c8894827716ac4fd402f8d661cac428884900421a5444a82250b2a16ac4b6820f06e205fc12380cd0e9a1f8c147400f8022008406b952531725bbcb3381ad001a003c3598475112a03a461e82b5005e0afa007c0210022035cb339a73001e62e4a9280e9052a04ecb3380392dde08f4a6f852081af4e7439f82d10ff666fca9280d6802303a400881b52d065d1c34387fb00421804aba850b10a21cac5b3816f0b56089444a41b5845e03a41e880e91a4e024410f86dd00221cfc6fd8f65038e5a8434797bb05a65ffc21d829914361a3422c85d30b2611cc1b785ab0efe1eec428821c82df64fc34380210b56140c07484950902121cbd885930fe21d0c0b78640802306d401080e90022200424b84912d061a1c120808b096a2144359871e811703a47f48def2d060f44045817f0a490906ce2943c802306d407482412d0609143f899e90a1e0044096424581d206d412096832f62) (ReplayFast.packedGroup 6 0x3dc0328a7701ce013400183d106e203a4123979b00d22124141858d087e6252034c96d01d20a3c034993d0506214416a406d800e03a40e383d0809b000c00d80e9000e0014421884f009a17c4141806d00d301a4518905704da0df2036c5030b5a02c2034c28f016e2a5c13686c30345000e00d80e907a20dc400381e9074a094c128839d07464dec034800300da213406682832cc606ac21e84d312da0a3c06286c1104626b44a48095016e298456c834b05f5025652180c92b5901b6036807f814610fc524406d803603a41e880690006001c128800526f60e8c12983a50bfe048c0d582832642134c53b80c5051e16342b640698eb6001a00dc00b01d20f441b8800703d207947b680ed00360e941ce83a314e22a0c5268a8514de0d3409a861727f5006ebe180068017001c07483d11eca048c9ce800b0bfe30a40ec84ac801703a41e88007009a092c0b180b10b02002c2d785ab12da071c7b2824b06e2048cade936901ce4e74123829d019a64f414797c70035013629c85490255002e00380052e3a002c0d887310505002e00380e907a2092c005801b83e60e140fa400b81d20f44181812b000e03a41e8824b2f865c749c681c70a76134cb2984f8800f03a40028d27000e30c462783d1273a0b4401f801b073e264c02680692be208a410c820d087e43148e8918923a604fc175832d174e213c0054069800a03a46938c31000e4e743049a652f6d013600280e91a4e30c4003939d00360f444c986092f6e01a4d328c3103ca46ac114804d027e28dc0f5919123be08c4845401b81d200146938007273a006c034d7ab0245013686681ff21b9006e02680e9000a30c469380070c125edc0d68c4f07a24e74168803f2be2048caf281d700d2006c03680bd00fe2134427808b82120a0a03fc0e9000a349c6188007189e0b4430497b7035a00fcaf8939d0246075c03483d1009a579400d84cb00db4ae497892032526428c8da861105d603047bc401b81d230c4aee8d2726fa024c047803f2be202b41b8874709ce01b424c85af0996006a036c06d0e4a098c1bb406d8b1a13f43f79ac8803716542d782470b1a212442880cd003628dcb618995282e5594077401b803620945964069b1524fca026c0e9000a349c0038c31189e0f4430497b7273a0b4401f83bb0eea1dec3b48247015a16acaf897d92a166b7453b848907ba075c41588530e6201b4026806904525e6a034c363043208348c491d323a20bac51a404d9862349c01f95f1300a01341b1806923be425c8cf823b146101a60ff908b232208c4bcd404da49e4bc485181bb236900c621f869b005b493c978870525e900a60a9802d040e0da40d34007800e00140748d27186202b42d594b519d5001e07480051862349c01f8007089a4df2003c0e900520f444b680051862349c01f80ad2be200c403480cd02a60764bd5812300962864003874d048e210c02682630771001ecca800724f101a6074884d10a21634265924e809b03a469387a702a61c842ff861b10a60e54a5b403181d200146188d2726fa024c047803f2be202b401481ad12da139c0168031109a210c42785af102e0a0c066858304da1d4c0c38173074e5e6c0ca82630c36081c0f281a702f60204084403181d200141e8837112da0eec12385a10e9a1d5c3a58755019a211c42882830b1a00c414787cd087e480c95c87e902ce0ca44ca88d9282e208440f861302d500b6cca821903fe4882014c0e9000a349c4b6802907a230c4bdb85d1007e05e401683a3073e069408f80f7035657c4032402d81d230c469397b70ba25ee40768965048e00b40268069257207449784069817a07fc0e891f4809b10fc927402d81d20134034820d094e493401681bf232e5e741ce825680d347543f091e2809b0864101920103a247c2014c00501d20f442708c311a4e00fc0bc82e12f6e1754bdc937f01da0064c4d8d4d12ca091c0db867d304a1f84003c20d23c50016074804d000e0084002807f0b5633acb41937b00d22144427872b093600a49e7811c8053008403f85ab000e03a40028ceb005101a603f80210b560134074800519d65a0cc9f806880ff0134074800500fe5a0c34380951002022caba88510f05022e010804d01d2001403f96830d0e025424888010482022c2b587c52a56329c44a4095809a03a4002807f2d0664fc01080e9009a001403f968326f65ec404c80690b26214442787270e56644c045407facce62e4d25406981d20134002968301325ec49bd8593025a1fc43598068800b03a40268007004209641b88095000a2004421884f0d5e1fc43fd828328d20b7c17080d5095a03dc04f8c39060a01fca5580b50596264c00586f504da337c8f080d115b101fe0108007009a001435787f10d4e1feca3480d5095a032c04f8843109e0a0c400809504b200842c795d109aa0dc416a828f00fe170c6b98992819702042b495bd0e8a0e2c1cd810b1acd01fe066828f0f1a163c07480210d2a574408491bd09aa049c0ae844531ce187c36184d300fe032cbcd40b5819a0a0c0108695016a164c23e94ab08b6007c1e5811102120ef4b31828f0b86031426f86c102b9031658a80b7147d027e0038021000a1abc3fd84ad01aa0b7ca348843109e0a0c35387f11002025412c8371009a1a549bd889502fe2fc404b809b019a)))) (q (q (ReplayFast.packedGroup 6 0x1fec448939d0c021ae40e484971cba0e2c39e93d0809b00146de84970bb6176438e939d1122072472e9593011a4c94132882b0fb9012e002885b1b85010e0028959212100ee4288fc31096010c524804300761dd43de8851109621143a3810f284a039c1808371009600d45f6825d17f5012e5e18bcb12da15540d9404380761dd43de8851109621143a380e5003a25b42358dcb08fe16844ca899f282e24ac0878301284a0dc407395630a56144a01dc85110960d6201cd6af0531009600280252e8d00c60028a1501b5009600280f11a4d0086002974680130014618400780360016002804d000a001c4668030800b02b40038009000a313ca92937d0426048a002c0ad1956001400380e900e6002401095932dda024c04785650b5657ac0958549343a38bc012803a8043048c003c007007600e4010804b2f42010a025c007004203a403984cf0585010e004836b0ff2117a003c039000e03a400496c5010600e400496c5189e01946a2800701d201cc15d80690096010c101921c8097002401c96c5189e0084074807321c6012cb8d406980e600e400496c5189e019415d82a3004203a488692af00970dac06f93450979010e039803900125b14627806505760a8c9d085d30ba2008400380e904061c2c86891ef06d6037c9a2804b07920a0a01cc039009900860218007001203a40398021208a01a47f882b9056e0a7c8398fd726f22322034c0390043001c03980090042313cb6293a12a4a17549be8cab015a084c14b81cc80cb001c0749225263a080c94040218076008424b8495097e03a403982c302ee38ba01dc00701d22ddc01d8b7c8087010c050804d800e03a43894043814200e601c80318012599c018403b800e03a45bb8cd91cc900c600380e901b249ec18f9030804b002440480250bb900b6b46815704a61232003c367000e0024016836d0062147c44a4031800e1a1c039880d10123a7405f971117e212940de402d8ff20db2003c00506da02ec074800907aa00b42d780310076010c00c800726ee32c4407400780e600240c180070395010e1b6802d0b5e4dec05d80e907aa00ec25080090062071c03992bb03e6097c0fc94c3094a174c2ef87850a36072a01dc00906da16bc01897bb049646540ef4031a6f654941168d13094100b6074836d07aa071c05d937b015e02b4018802d073a0e8c12984a50e5e1ccc32d864f0cce0e5427c85bb09a6150401d8c69038500ee1b680730012060c0e5880b1bc100b61b6800903ea552ccf48cfb2d6600b2018c36d015a01cc00485030b5a00c4aa58cfb196a02c2018c36d0b5a02bc05680e907aa02ec039839d04a61294397865b0c9e0e5440783c905de07c407f81ca805b01cc25580e9001212f40c1401b81b202e2008c88b158d002e2198086800b001405d8366800f0064653933312a1001607480052fc600142b5807300120a441b688090fee0384a1281233056072c2a4807b21de029a002c0052b7a0db4002879300121e6498f854701d2064c039808100f6001cae987c10cbe07741f8818109fe056a003c5470a86002407487b70eda202c1c88809020a037434584730e5e13fc10e400586da03a4b08856b0f860cc4aeb819300125d64405839110121fdc65380052dda01ac01e83dd01ba4cfca4094ab08b213f424c40058ad603a43e187f71012064c00483911016584419897592bae001403d80ab332e339c08288d7015e037434880d31f85001607496110ad61f0c19897590012329c404880b0ad64cfc0b195b90a92088446b8dd126f60952001c0070006465407483d101d20014ba3800300165ea430485d318324dfc07697ab000e07e4184809701360af49b485230056004400d8e7f12c9006e2e981f9013602740588593074a62d2008c0e92e8e4dfc07689650b62127427a82830b1a09dc1a4400b800e002c3ad80e907a2001c008825304a20e8c11380030016075cbd581ad000a0eec690802d06ae00ec00197ab000a03a400d843f0062494c8cb9091249e1ea4262401b80065eac0028247109a213c141801b019900ee074800300165eac00283bb03ae0f44003801104a2094c01683571a420e741d180390c464e74168803b087e0204123884d109e1dec045403ba042465c91490d705d604f451a40118006002c0eb80392f560044311939d007500b6016821b043241347fc8fbb0e16389201dc007271a00141dd80e92f7607cc7cc8ce933d2022404d803b009a00b4768924f2056164c21f8141008500b60328217005a46d49788e25214501967df8fff20d6419c3828e24809b0eec074804d043608648268ff91f7615e4712404d81d200ec026822321ae04f4518404d81d240847e48e11087e04fc2c980438ffa2dfa01dc03b24fe1b34111950c807754c4a3b4011800e4e34001800b2f5603a400281f303ea3e6467499e9013617642ef801126d20a0c0d88031048e058427d4011800e002c074800500060f44bdd8d2103ae06b442788511092001c67d829b03e6026c6748f99077603a49b480cd09960ee412382e700760c8c4b6801111b21d349d192fb24a64a5c0c791b880371ea41af86fd24f9002e00380e9000a5d1c8ca800381d200140019747141203ca001c0e907a2001c00d800300861d6c00540438d1a3d7a005c06d01d2001400581ab0246010c00d85ff2642) (q (ReplayFast.packedGroup 6 0x14c5e040138e3a004a094c09f105e01c2093c2c50262047c09380e500b5049e01e80e5146a21cc01e82c5023e0394521859b022a042c5229463128e25d44a688f51286502c274810f0ad61e541b996c302461d1c49084ef053a68643168527267e03543889971082e28fa091c795075e3d0427e809c823f047c090c0e51485047e07282c5149200f4072811512a6673cab5801b10e625b451a810b2eb6165c2778a450822518c187833d2a09003621a800d03f5047612d81da822b00f43e44113830a01e2088c03d0241043601e93db2b4e216c2598012819f033c0728a2e821723a402640cf807a033a081c03d1a0a00745b840d9807a11ac5e440ab807a0d12007c03d00aa00843438099018a15fc00780b103f2003406c87f11ade2152007c021007e0154010884b108a143c002c00f000902a60108dfb00c5018603080a92cce003444a81028153040c3ad8006809b15ac42287950b7a11d41a38e830db21b4ca0d95c90f86199438d841b0f86013408680ab01525bb401040ab8f0e02ac09140a5807a2efc00e8142810b00f417f84a901ca2f4c0428be680cb0cf418d8088806300f47e1400f801e00c2030c03f0216018403280a480c301847a2410b80e2018493d41098f821f1c3cb8392800b001408e4099800a026202cc00500b1041e0029876820b00141f34103800a145207fc00506c100a60028028805f001401740fd800a065a07bc00508cd03ce00281ce81e3001413f40ef800a0a4a076c005297103a6002883081c700140b040e1800a189a000c0050001009e002802681bf00143a840dd800a53fa06dc00506a103660028c9e81af001422540d3800a040a068c00532d102a600280a8819b0014c5e40cb800a607a062c0052f6103060029732817f0014b1d40bd800a4b7a05dc00525b502e600292e8816f001440b40b5800a2042057c00524a1029e00292fc814b00148b940a3800a4a42050c0051d7d027e0029246813b001496e409b800a3c6204bc0051e35025600292b6812700148d84091800a4ad2046c0052411022e00291d4811300149594087800a4bba03dc00525e501e600291ba80eb001495e4073800a4a62038c00524a901b600292e480cb0854035406184320d4a02ec16d0c7236d400e8bbc80a7039400e8dba809f001403187f10ff6014c2d7804e8007000c2d7805500af041c7e14055800a5a0a029c4110a32000e0018060809f5a0c03289548087149c208851c807f00140524023872a0e3442a401b86f6039400e83f30f020e1c33540138dc21b4c01f961d0df6009437086d90dbe004c0d6801b10921c84392882f007e58c401186e12c62010c0028fbb207a01b48234043843601aa011c00500d649349259247204211c40119091010e465c12b8f83084a01c407280788047001403585e92042492c236804f232e3e0c01181c0807f001400d882f0e4a1c8442486df0dc200940358c31007e010c926924b00a601740278057232e01547c14053800a47549239091047e2482021c005003620bc42486e100a6010c039819680db08d41df8a8c80a7001436f86e11862006c3908025007e0174009804f03c9006e3708005003658c40e74013800a1b8401280131092006c0fb81ce80271b7c370807500264504027806d000a01ec0e9805280f7001403d81b923761c848d9407b800a3e7c3908f9a80db001492a91971f061c842e64013800a01d4370806d105e01ec84892470026465c043c2431241004e00286e100f6491c84897830026248411f86f723a901ee490826f076901e60fe8a5680e708d41e18a8c80db001437092552152248400286e1046208ac8dd85cb2411015e0028239232d013e0028057237e21846184025800a5d1c03680052e8e349c048804f043e4aecb24802510ea1b8404892bb31e216f4133883d0a7a153c4ad98d0804b00143708d272e8e024495d98f12b82009402785bd324a09444bb883d0a7a3fccc4e8260809f00142de802100f21b840398d270122013c126825112ee009495d873b107a14f403d865b1fe61dfa03dd1ab03c5013e00280791a4e1b8440d806b00f6092c027821124a1013e002804f2122085483b404f800a06b437d804f232e085488b404f809e0bd2041c82b076d01ee03c86e100f60edc41c407b909201e4370807b107a16440aa8fc280f7212408a407980da0082039c84535a501b6002814880d7001497c8003000a0d741da406980f207f2031c0051a4d01362fd850a809700140f5826d23aa621c927400f801e00f6001800507ad003e9ce800f000a5a0c166809b012e1302007c005273a180401e800f00961fd440380630fce1ad402686871cba562a032c0051cba07249e8406380961a9c3fd939d1bf601860028dc280970014007803d273a180444886b72aea3eacb3d8e5d0392378c24a84970d060cec99280dd003e370c00281c91cba000c02587b50f7a1eec66489a52e6a07540f3820510f90136002850703921a1c1c5400f800a003c9ce8f42801f003c00287fb273a224472e81c900d20194afe810116cd003e00287fb11224e7472e81c900d20194026800f108a6282007c5db0ff6180403486b9092e00f49dc932501ba000c00f80610f6a1ef4007819b00c5018620a85db0ff618045b388550a2e0e3c2a88061001d01a63fd86830d4a06bc4574065800a) (ReplayFast.packedGroup 6 0x3c01d86030d4a1ab4019871d0e4e001401c803f00462154415801909a200f4017805d03ae10e4026405d807a00bc0f28199009b006c1c0403f809a549200cc82b104e621c127986e800b003c01d80330086017402a8727310e2254b0c801907d60012019c03b006600fc01cc03d00725e849db403f8066010c02e4033807600fc01d8603090e003c0218067271600f433386ad0d4a10bc39a806d01ee5c740194067aa4a00ec2488487001e010c2c18589296a1da420496db0162036a01dc03d00ce00ec27a8043001e121401c97a108f6164c035800680db20cc1e2406ba716182ca92872d0e4a0024347806b009b223c026406b807a008c035946910a901ae3478083104e05a42dc403b808600ec0034069801a3f0a01dc03d1f86010c43480672a4a011c007803b01da1f2c20f939d08b64e2c1ef98fc807700f401d80670c16003c42a800d0cce0eaa01dc0670c16549400780430cca223c01d80530f8a11642a5849f0b56398c9c5406780860082007d37f0086003c02ec0c5004202649db400f80864dfc01e800f1f85015e30580a880a71994124404d80760922021c03d0926015a01cc50300564e2a014c03d0e6e1cc442a882f0dc20e0407e402786424e4406740258f42046ca944011948e00f40c8400d801a0b1c03d81270022033c08a863d0abe0c84095837329ce263c00ec8f509e1004601e800d002200740958115004a010c02682c50abe0c4c01380d907e61e3cb4996570b522f0a013c03d004a010c0068011009a0b1400e812b01ca292417e82c6804b00f400e83590072009401483af0256012c0138ce9007a07ac034808a804f0ebc1b880ff004d012e01e8920807300f40128029075e003449080b3075e00e4417802799da009a01cc07101be08dc118808d014e0a1c03c4029807a0ebcc6a4025821e00f400e8011001a00941cc8365007262745b38115060e576c025801b1aae01b405e80bb02e6008c20e8029071e62fc04e404b87320c1c6b74039807a0044006802507320b1403b81051ade006a012c65b078a1c9c01281711ade00a601e801b02b203f2006c011003a046c1d6864d058a01fc0148a7900720032014c01d0022193403f812d0219003601e811b075a1ec43d09161273256a4145800d0c9a012c7cb817301c200a41c684b28097046c1d6828d0f621e848b093992b520a2c006805501e210240564039851a10a2008c01d025600e4008834301ca2922008c03d003a00e409387a710b668a401e801d0072049c3d3885b002203e40728ac716da09cc0384011807a007401c81270f4e0444033885b022a157c072812b075e3ccc036808506e603d45d3801117425d3433a946e807300f401c80530c5a04ac00e804b02063ccc042809500ba01d41f9806b13024f0201cc03d00a618b4095801d0096040c799808500ba025403a83f3075e13f4091806b01220bc404980390f2a1f643b1883d0f8a3ea429f406b9e6613f40488f3309fa048c17480a280a700f409581150156007406c804b02063ccc042805d00ea026c5e185a90f2a014c20383af00d604b441e86bd0d3615ca035c03d003a036408a812b0156012c0818f33010a017404a807501362f0c2d48053080e0ebc34d806b0ae61acc35e8d430afe16242c887db02a23d5426b409b9e6642e40294075869a036202ec03d012a0fcc02581031e66014c04283af003a0364055812b022a05b402e855f0f1e0d3401e885b0222026c036807500ce0bcc29a40958236012c7d981028097007406c80ab0d36089c04a812b009602aa04ac01d087e036203dc03d03f9007601e81fd01ca290c03d8127003a032c1d68311022a027c4a289330129027e27480c6812b045431c855f06820b1a03dc03d022a04ac00e8127014a02d405c8121017e13a42d6850300f620fc3e985bd013e0f0c06095070e321af434a883b107a02dc20f853d0a9e1ddc7ad98c90129030627489730782030204fc1150256049c05280b50172048405f8279013d02fe2d680e506e20eb41d780bf16da09cc06694691eb5033627483cd11e203062b28426817f13a418b827d1c7a26142b8856f11c2051ca34841081730cfc09540b5803a0a0a052c127003a045431c828280f700f400e87d3025604549ed80a512a616b41fc80bf008603bc05c80e5024e0cf403d80b501d102e601e83f3015605b414086392551029605c87d327b600740958115014a03940758639002225b418b80c1019a4b145ee40c1807a1f4c060842b023a2402075c7a7017e0cfc03d40a5807a00743d380bf0fa604ac2de8115015618e403d80a50342102c08180eb03d64872052c115019a029498683e512d902fe3e980bf31ed02e601e801d0fbe04ac08f816d015655ac08184db32ed02d61408010803b00f4b7394fb10821f4c3ef812b003a047c0b6810307e6570c0268f9903d6115440280ce803b210406880d3019a045409880b5017225b400e96e701a221041f280a5173e03e618b8074816b04ac08a80f9016a25b207cc0d102560cfc05240b5867e00f40d0884101f21af436c86d30dbe0fbc029845d016903e642083ff29f60f84a8b81070a9e1e7c2be8ced01f104c601e81150256034442080d3019a04c45e18dbf069602e2098c03d01a603440a1884101ca2fb41f2833f017104be19e8410825700f44394053807a))) (q (ReplayFast.packedGroup 5 0x354d0a82830466007c05980c3358228fa001c0010032039451e8a430aaa165c52587d106f204542719569066a24740738011283a28d2000c0310256004c141807b01ca290c00680090fa615a400080110006017c00793db12da1af400580c9050a00949a586e90dca0d6c015968d009d002e14195ad128e25d4ca89653019d000e000800900260a0c03d80e514860034001800a8003002403d883f2eb604bc000400b80f6039451a810f0506290c008831700161044a44833d054a006ca1b8072801751a4cd7896d019e165c45d4003801a15a408787d301ca03241429625269616bc016800300560f3ca554009801a00240879ab3021e002403d80e51492016c0098283001a033c13d800b075e00841cb80d7082100860728a3506e60c54044400b850609ec3ca80e500960dd409480a1015e690c3628a3e800300342b3879500260a0c03d80e50b7a000404b9611021e01f40059a430192021a004c07b01ca292402d8013050600340048111010209ec038401380f60394521800d0b7a04ac010896d01a611e4524801100b615740378a3d0052004c01798fb13366964011402f821e004403d80e50ac2140c2de874734de52d429181010b020494aa3882d02e900a603d80e508f216f40378a3d021e00440698a490ac2140c014874734de148c08080fb27b263f40258a35019e62bc08940298aba01ec07298fb133668a4011c93309e50086095807b00422104a7d811d00950086095807b01ca290c0068a4900b61f3c03d810f021615a40088fa33006268407388f5024a45f40408d6f019e0be4025401b807a011200cc03d0769005601e82c0801f00f441d4009807a216a003c03d0765001600285810b1616142c88007092a0024b8880548013001c3528603090e54949bf80090cca223c08483fd00a61c743ba8393271610349da81d70c55002601e80070d5a125400480050b2216142c585812e2203da003c03d001200142c880431102008427a95250c16011c200841f0ee22154003400981a200142c885850b161604004937f001e00840318489011e4cec36995c10e6260b41f6989d016216442ef9911002a0162007c00926fe001424a86a526760152004c0090da61a94724803d00d1002600486ab00ad0026002933b0012036c24a80f28013001499d80d1108a00240208489092a023c0319525001e1c847c786e1105e03f400c803d003600a200cc1170519003e002933b001212540319525091216043988e490c9e4e2c1c58769296900261c780050b22002402a848708621c74023883d001e00c4006813702724e5c9c1400f8b0a162c018800d029a05d2002c03d0086) (q (ReplayFast.packedGroup 4 0x28fc08c9349078e001a004c12b0032000c0728005147a002c00482828017000400c841101ca292c521815f002a043c19e800d009614a4ad18867147e26b451a89490f325074aa29839006e339cd218114800b00640728a43000a057c00a4005803204ac0018005002200241418411001600360008019067a039452587d106f2290c087800d146a1e4419b9a41019e15c4d59974902290036ac883a900ca033a005c00100320394525812b0006001400880090506012c08780168013212c030400580020064001841101ca292c09587d106f2290c2ae805130220c744b689a9006224ccb0d8747292a0bb4a1f83f5022a13dc14186ad01da03741ca954726d2062420780068007000400c80e5149604ac3e88379148651a44b68597000616bc0048115001600443c683352e9213741418a3f0d5a00149a3400b80120454000801901ca290ca34896d0aaa165c0188a4b0fa20de43b78049050613a4a319749123a25042988a351226505cb66811b2b1e2084ad1905703de0ea4a9f90590b22038a004c00b28d225b400480308017000400c80e50062292c1bc80113022009c4d7810f11ea66bc27880ce8007000400c80e5025651a44b6803114960de40878003335e033c00480113022009c00e89ae8013000400c80e51496290c3b783d332e2) (ReplayFast.packedGroup 1 0x400c80e5148600d4000801901ca292c521812b06f2000c2088005147a16640af8015021e0024008855d00a20cd44b6828509c613642d6934d0506)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38329 : (runProg 6 (evenMask 217) (s38329,get4 s38329 0) p38329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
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
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h72 h76 h78 h81 h88 h92 h93 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3198,Z6956,(R u1 Z3 1)⟩,⟨(R u22 Z1098 22),Z4248,Z7600,(R u22 Z1098 22)⟩,⟨Z1781,(R Z5189 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6014,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3375,Z7092,(R u76 Z187 76)⟩,⟨Z1255,(R (R Z4796 u8 8) u72 72),(R (R Z7687 u64 64) u88 88),Z1255⟩,⟨Z1975,Z5299,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3641,Z7283,(R u76 Z501 76)⟩,⟨Z1397,(R (R Z4874 u8 8) u72 72),Z7803,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5540 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R (R Z6568 u64 64) u92 92),Z2844,Z2844⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z3849,Z7484,(R (R Z934 u81 81) u86 86)⟩,⟨Z1580,(R Z5114 u78 78),Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R Z5667 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z6819 u88 88) u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z35,(R Z3235 u64 64),(R Z6973 u88 88),Z35⟩,⟨(R u22 Z1114 22),Z4692,Z7628,(R u22 Z1114 22)⟩,⟨Z1852,Z5231,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6086,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3463,Z7137,Z247⟩,⟨Z1310,(R (R Z4826 u8 8) u72 72),Z7719,Z1310⟩,⟨Z1994,(R Z5347 u112 112),Z1994,Z1994⟩,⟨Z2755,Z6416,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z606 76),Z3694,(R Z7411 u88 88),(R u76 Z606 76)⟩,⟨Z1431,(R (R Z4891 u8 8) u72 72),Z1431,Z1431⟩,⟨Z2204,Z5584,Z2204,Z2204⟩,⟨Z2871,Z6612,Z2871,Z2871⟩⟩,⟨⟨Z982,Z3879,(R (R Z7511 u64 64) u88 88),Z982⟩,⟨Z1605,(R Z5131 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2335 45),(R (R Z5720 u93 93) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),Z6863,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3292,(R Z6997 u92 92),(R u65 Z68 65)⟩,⟨Z1164,(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R Z7649 u88 88) u92 92),Z1164⟩,⟨Z1884,Z5250,Z1884,Z1884⟩,⟨Z2650,(R Z6194 u92 92),Z2650,Z2650⟩⟩,⟨⟨Z340,Z3545,(R Z7201 u64 64),Z340⟩,⟨Z1326,(R (R Z4842 u8 8) u72 72),(R Z7745 u92 92),Z1326⟩,⟨Z2032,Z5382,Z2032,Z2032⟩,⟨Z2795,(R Z6460 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z685 16),Z3758,(R Z7429 u88 88),(R u16 Z685 16)⟩,⟨Z1522,(R Z5061 u78 78),Z1522,Z1522⟩,⟨(R u107 Z2232 107),Z5614,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z999,(R (R Z4004 u8 8) u72 72),(R Z7545 u64 64),Z999⟩,⟨(R u16 Z1631 16),(R Z5150 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2453 16),Z5776,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3100 u92 92),Z6898,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,Z7023,(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z4779 u8 8) u72 72) u112 112),(R Z7668 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1936 109),(R Z5267 u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2670,Z6320,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),Z3589,(R Z7236 u88 88),(R u65 Z446 65)⟩,⟨(R Z1356 u92 92),(R (R (R Z4858 u8 8) u72 72) u93 93),Z7772,(R Z1356 u92 92)⟩,⟨Z2057,Z5509,Z2057,Z2057⟩,⟨Z2822,Z6502,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z793 16),Z3811,(R Z7451 u92 92),(R u16 Z793 16)⟩,⟨Z1538,(R (R Z5083 u78 78) u112 112),Z1538,Z1538⟩,⟨(R u107 Z2270 107),(R Z5638 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,Z6779,Z2975,Z2975⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4124 u78 78),(R Z7575 u88 88),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5853 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3176,(R Z6936 u92 92),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,(R Z6961 u92 92),(R u1 Z18 1)⟩,⟨(R u22 Z1102 22),(R Z4496 u112 112),(R Z7604 u64 64),(R u22 Z1102 22)⟩,⟨(R u43 Z1793 43),Z5198,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),Z6046,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3385,Z7099,(R u1 Z206 1)⟩,⟨Z1278,(R (R Z4814 u8 8) u72 72),(R Z7693 u92 92),Z1278⟩,⟨Z1982,(R Z5305 u112 112),Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z6372,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3663,Z7287,(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),(R (R (R Z4878 u8 8) u72 72) u112 112),Z7819,(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5549,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z6580,Z2852,Z2852⟩⟩,⟨⟨Z957,Z3860,(R Z7489 u88 88),Z957⟩,⟨Z1584,(R Z5118 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z5686,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R Z6825 u88 88),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3239,(R Z6977 u88 88),(R u1 Z39 1)⟩,⟨Z1149,Z4716,(R Z7634 u88 88),Z1149⟩,⟨Z1859,(R Z5236 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6122 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3493,(R Z7144 u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨Z1314,(R (R Z4830 u8 8) u72 72),(R Z7726 u64 64),Z1314⟩,⟨Z1999,Z5356,Z1999,Z1999⟩,⟨Z2771,Z6428,Z2771,Z2771⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3710,Z7415,(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1439 u12 12),(R (R (R Z4895 u8 8) u72 72) u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2212 43),(R Z5593 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z6628 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z986 u81 81),Z3883,(R Z7523 u92 92),(R Z986 u81 81)⟩,⟨Z1615,(R Z5137 u78 78),Z1615,Z1615⟩,⟨(R u45 Z2339 45),(R (R Z5743 u93 93) u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3067,Z6871,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3299,Z7002,(R u1 Z89 1)⟩,⟨Z1172,(R (R (R Z4766 u8 8) u72 72) u78 78),(R Z7653 u88 88),Z1172⟩,⟨Z1888,Z5255,Z1888,Z1888⟩,⟨Z2654,Z6298,Z2654,Z2654⟩⟩,⟨⟨Z344,Z3559,(R Z7217 u92 92),Z344⟩,⟨Z1338,(R (R Z4846 u8 8) u72 72),(R Z7755 u92 92),Z1338⟩,⟨Z2041,Z5391,Z2041,Z2041⟩,⟨Z2807,(R Z6472 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z732 16),Z3762,(R (R Z7433 u64 64) u88 88),(R u16 Z732 16)⟩,⟨Z1526,(R (R Z5068 u78 78) u112 112),Z1526,Z1526⟩,⟨(R u107 Z2237 107),Z5619,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2949,(R Z6712 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z1003,(R (R Z4012 u8 8) u72 72),(R Z7560 u64 64),Z1003⟩,⟨(R u16 Z1639 16),(R Z5155 u78 78),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2496 49),(R Z5781 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3104 u92 92),(R Z6905 u88 88),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3326,Z7029,(R (R Z162 u8 8) u12 12)⟩,⟨(R u22 Z1202 22),(R (R Z4783 u8 8) u72 72),(R Z7673 u88 88),(R u22 Z1202 22)⟩,⟨Z1947,Z5274,Z1947,Z1947⟩,⟨Z2674,Z6332,Z2674,Z2674⟩⟩,⟨⟨Z466,Z3596,Z7244,Z466⟩,⟨Z1361,(R (R Z4862 u8 8) u72 72),(R Z7781 u64 64),Z1361⟩,⟨Z2066,Z5515,Z2066,Z2066⟩,⟨Z2830,Z6528,Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3823,Z7455,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5087 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5642,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2982,(R Z6792 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z1042,(R Z4152 u78 78),Z7579,Z1042⟩,⟨Z1755,(R Z5176 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z5858,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3182 u64 64),Z6941,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3206,Z6965,(R u65 Z23 65)⟩,⟨(R u22 Z1106 22),Z4588,(R Z7611 u64 64),(R u22 Z1106 22)⟩,⟨(R u107 Z1827 107),Z5206,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6056 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3415,(R Z7109 u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z4818 u8 8) u72 72),Z7699,(R (R Z1301 u81 81) u93 93)⟩,⟨Z1986,Z5311,Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z6394,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3677,Z7398,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1415,(R (R Z4882 u8 8) u72 72),Z7833,Z1415⟩,⟨Z2177,Z5563,Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z6588,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z967,Z3866,Z7497,Z967⟩,⟨Z1588,(R Z5123 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2327 109),(R Z5701 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3018 43),(R Z6839 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3250,(R (R Z6981 u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z1154,(R (R (R Z4754 u8 8) u72 72) u78 78),(R Z7640 u88 88),Z1154⟩,⟨Z1867,(R Z5242 u112 112),Z1867,Z1867⟩,⟨Z2636,Z6148,Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3500,(R Z7171 u64 64),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1318,(R (R Z4834 u8 8) u72 72),(R Z7732 u64 64),Z1318⟩,⟨Z2012,(R Z5363 u93 93),Z2012,Z2012⟩,⟨Z2781,Z6440,Z2781,Z2781⟩⟩,⟨⟨(R u45 Z622 45),Z3719,Z7420,(R u45 Z622 45)⟩,⟨Z1488,(R (R Z4899 u8 8) u72 72),Z1488,Z1488⟩,⟨(R u43 Z2222 43),(R Z5599 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2889 u88 88),Z6658,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z991,(R (R (R Z3977 u8 8) u72 72) u78 78),Z7533,Z991⟩,⟨(R Z1619 u93 93),(R (R Z5142 u78 78) u93 93),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5754,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3077 u64 64),Z6884,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3308,Z7006,(R u1 Z101 1)⟩,⟨Z1188,(R (R Z4771 u8 8) u72 72),(R Z7657 u88 88),Z1188⟩,⟨(R u45 Z1898 45),(R Z5259 u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2662,(R Z6304 u88 88),Z2662,Z2662⟩⟩,⟨⟨(R Z348 u72 72),Z3572,(R Z7226 u64 64),(R Z348 u72 72)⟩,⟨Z1342,(R (R (R Z4850 u8 8) u72 72) u93 93),(R Z7761 u92 92),Z1342⟩,⟨Z2047,Z5402,Z2047,Z2047⟩,⟨Z2812,(R Z6480 u88 88),Z2812,Z2812⟩⟩,⟨⟨(R Z772 u80 80),Z3767,Z7440,(R Z772 u80 80)⟩,⟨(R u22 Z1530 22),(R Z5072 u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u107 Z2241 107),Z5624,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2960,(R Z6719 u88 88),Z2960,Z2960⟩⟩,⟨⟨Z1007,(R (R Z4028 u8 8) u72 72),(R Z7567 u88 88),Z1007⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5160 u78 78) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2506 113),Z5786,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3121 45),Z6911,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3351,(R Z7035 u64 64),(R (R Z166 u8 8) u12 12)⟩,⟨Z1208,(R (R (R Z4788 u8 8) u72 72) u93 93),(R Z7679 u88 88),Z1208⟩,⟨Z1959,(R Z5280 u112 112),Z1959,Z1959⟩,⟨Z2678,Z6342,Z2678,Z2678⟩⟩,⟨⟨(R Z483 u12 12),Z3616,(R Z7253 u92 92),(R Z483 u12 12)⟩,⟨Z1365,(R (R Z4866 u8 8) u72 72),Z7787,Z1365⟩,⟨Z2078,(R Z5521 u93 93),Z2078,Z2078⟩,⟨Z2835,(R Z6540 u92 92),Z2835,Z2835⟩⟩,⟨⟨Z923,Z3827,Z7459,Z923⟩,⟨Z1572,(R Z5105 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z5646 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,Z6798,Z2986,Z2986⟩⟩,⟨⟨Z1084,(R Z4176 u78 78),(R Z7588 u92 92),Z1084⟩,⟨Z1770,(R Z5180 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z5978,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3186,(R Z6945 u64 64),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3210,Z6969,(R u65 Z28 65)⟩,⟨(R u22 Z1110 22),Z4644,Z7623,(R u22 Z1110 22)⟩,⟨Z1837,Z5225,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6066,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,(R (R Z7117 u64 64) u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z4822 u8 8) u72 72),(R Z7704 u64 64),(R (R Z1306 u81 81) u93 93)⟩,⟨Z1990,(R Z5335 u112 112),Z1990,Z1990⟩,⟨Z2748,(R Z6404 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u107 Z556 107),Z3686,Z7403,(R u107 Z556 107)⟩,⟨Z1422,(R (R Z4887 u8 8) u72 72),(R Z7839 u64 64),Z1422⟩,⟨Z2200,(R Z5577 u112 112),Z2200,Z2200⟩,⟨(R Z2866 u64 64),(R Z6597 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z971,Z3875,(R Z7504 u88 88),Z971⟩,⟨Z1592,(R (R Z5127 u78 78) u93 93),Z1592,Z1592⟩,⟨(R u45 Z2331 45),(R Z5713 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3035 107),Z6850,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3261,Z6990,(R u65 Z64 65)⟩,⟨Z1159,(R (R (R Z4758 u8 8) u72 72) u78 78),(R (R Z7644 u88 88) u92 92),Z1159⟩,⟨Z1876,Z5246,Z1876,Z1876⟩,⟨Z2645,Z6174,Z2645,Z2645⟩⟩,⟨⟨Z320,Z3506,(R Z7192 u92 92),Z320⟩,⟨Z1322,(R (R (R Z4838 u8 8) u72 72) u93 93),(R Z7737 u92 92),Z1322⟩,⟨Z2021,Z5374,Z2021,Z2021⟩,⟨(R Z2785 u86 86),(R Z6452 u88 88),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u109 Z659 109),Z3735,(R (R Z7424 u88 88) u92 92),(R u109 Z659 109)⟩,⟨Z1492,(R (R Z4903 u8 8) u72 72),Z1492,Z1492⟩,⟨(R u107 Z2227 107),(R Z5605 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z6674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z995,(R (R Z3984 u8 8) u72 72),Z7537,Z995⟩,⟨(R Z1624 u93 93),(R (R Z5146 u78 78) u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5763 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3083,(R Z6889 u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3315 u112 112),Z7014,(R u65 Z117 65)⟩,⟨Z1192,(R (R Z4775 u8 8) u72 72),(R Z7663 u88 88),Z1192⟩,⟨(R u109 Z1924 109),(R (R Z5263 u93 93) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,(R Z6312 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z414 1),Z3581,(R Z7230 u88 88),(R u1 Z414 1)⟩,⟨Z1352,(R (R (R (R Z4854 u8 8) u72 72) u93 93) u112 112),(R (R Z7768 u64 64) u92 92),Z1352⟩,⟨Z2051,(R Z5408 u112 112),Z2051,Z2051⟩,⟨Z2818,(R (R Z6490 u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z776,Z3793,(R Z7445 u92 92),Z776⟩,⟨(R u22 Z1534 22),(R (R Z5077 u78 78) u93 93),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u43 Z2245 43),Z5628,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2968,Z6728,Z2968,Z2968⟩⟩,⟨⟨Z1019,(R (R Z4036 u8 8) u72 72),(R Z7571 u88 88),Z1019⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5802 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),Z6932,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z177,Z3357,Z7078,Z177⟩,⟨(R u22 Z1216 22),(R (R Z4792 u8 8) u72 72),(R Z7683 u88 88),(R u22 Z1216 22)⟩,⟨Z1967,Z5290,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3633,Z7261,(R u76 Z489 76)⟩,⟨Z1381,(R (R Z4870 u8 8) u72 72),(R Z7793 u64 64),Z1381⟩,⟨(R (R Z2097 u72 72) u112 112),Z5530,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2839,(R Z6554 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z3831,Z7475,(R (R Z930 u81 81) u86 86)⟩,⟨Z1576,(R (R Z5110 u78 78) u112 112),Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R (R Z5658 u93 93) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,Z6812,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z4212 u93 93),(R (R Z7596 u64 64) u92 92),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1777,(R (R Z5185 u78 78) u112 112),Z1777,Z1777⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3193,Z6950,Z3193,Z3193⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3199,(R Z6958 u64 64),(R u1 Z4 1)⟩,⟨(R u22 Z1099 22),Z4420,Z7601,(R u22 Z1099 22)⟩,⟨Z1782,(R Z5190 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3378,(R Z7094 u64 64),(R Z190 u72 72)⟩,⟨Z1266,(R (R Z4797 u8 8) u72 72),(R Z7688 u92 92),Z1266⟩,⟨Z1979,Z5300,Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z6362 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z505,Z3654,Z7284,Z505⟩,⟨Z1403,(R (R Z4875 u8 8) u72 72),Z7808,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5542,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,Z6570,Z2846,Z2846⟩⟩,⟨⟨Z936,Z3854,(R Z7485 u64 64),Z936⟩,⟨Z1581,(R Z5115 u78 78),Z1581,Z1581⟩,⟨(R u109 Z2320 109),Z5670,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2995,(R Z6820 u88 88),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3236 u64 64),(R Z6974 u88 88),(R u1 Z36 1)⟩,⟨(R u22 Z1115 22),(R Z4696 u112 112),(R Z7629 u64 64),(R u22 Z1115 22)⟩,⟨Z1853,Z5232,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6094,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3465,Z7141,(R u22 Z267 22)⟩,⟨Z1311,(R (R (R Z4827 u8 8) u72 72) u93 93),(R Z7722 u64 64),Z1311⟩,⟨Z1995,Z5348,Z1995,Z1995⟩,⟨Z2762,Z6418,Z2762,Z2762⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3696,Z7412,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R Z1434 u12 12),(R (R Z4892 u8 8) u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2205,Z5585,Z2205,Z2205⟩,⟨Z2872,Z6614,Z2872,Z2872⟩⟩,⟨⟨(R Z983 u81 81),Z3880,(R Z7512 u92 92),(R Z983 u81 81)⟩,⟨Z1606,(R (R Z5133 u78 78) u112 112),Z1606,Z1606⟩,⟨(R u45 Z2336 45),(R Z5721 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3045 107),Z6865,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3294,(R Z6999 u92 92),(R u65 Z69 65)⟩,⟨Z1165,(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112),(R (R Z7650 u88 88) u92 92),Z1165⟩,⟨Z1885,Z5251,Z1885,Z1885⟩,⟨Z2651,Z6198,Z2651,Z2651⟩⟩,⟨⟨Z341,Z3546,Z7206,Z341⟩,⟨Z1327,(R (R Z4843 u8 8) u72 72),(R Z7746 u92 92),Z1327⟩,⟨Z2034,(R Z5385 u112 112),Z2034,Z2034⟩,⟨Z2796,(R Z6464 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z688,Z3759,(R Z7430 u88 88),Z688⟩,⟨Z1523,(R (R Z5062 u78 78) u93 93),Z1523,Z1523⟩,⟨(R u107 Z2233 107),Z5615,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),Z6694,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1000,(R (R (R Z4008 u8 8) u72 72) u93 93),Z7548,Z1000⟩,⟨(R u16 Z1633 16),(R (R Z5152 u78 78) u112 112),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2456 u64 64),Z5777,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3101 u92 92),Z6902,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,Z7024,(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R (R Z4780 u8 8) u72 72),(R Z7669 u88 88),(R Z1197 u88 88)⟩,⟨Z1939,Z5268,Z1939,Z1939⟩,⟨Z2671,Z6322,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z449 65),Z3591,(R (R Z7237 u64 64) u88 88),(R u65 Z449 65)⟩,⟨(R Z1357 u92 92),(R (R Z4859 u8 8) u72 72),Z7774,(R Z1357 u92 92)⟩,⟨Z2060,(R Z5510 u93 93),Z2060,Z2060⟩,⟨Z2823,Z6518,Z2823,Z2823⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3816,(R (R Z7452 u64 64) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u22 Z1539 22),(R Z5084 u78 78),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u107 Z2271 107),Z5639,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2976,(R Z6781 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4140 u78 78),(R Z7576 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,(R Z5171 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z5854 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),Z6937,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3203,Z6962,(R u65 Z19 65)⟩,⟨(R u22 Z1103 22),(R Z4516 u93 93),Z7607,(R u22 Z1103 22)⟩,⟨(R u107 Z1815 107),Z5201,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6050,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3388,Z7103,(R u1 Z213 1)⟩,⟨Z1283,(R (R (R Z4815 u8 8) u72 72) u93 93),(R Z7695 u92 92),Z1283⟩,⟨Z1983,Z5307,Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z6374,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3665,Z7288,(R u43 Z532 43)⟩,⟨(R Z1410 u92 92),(R (R Z4879 u8 8) u72 72),(R Z7822 u64 64),(R Z1410 u92 92)⟩,⟨Z2155,(R Z5554 u112 112),Z2155,Z2155⟩,⟨Z2853,Z6582,Z2853,Z2853⟩⟩,⟨⟨Z958,Z3861,Z7490,Z958⟩,⟨Z1585,(R Z5119 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2324 109),(R Z5693 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z6826 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3241,(R Z6978 u88 88),(R u1 Z40 1)⟩,⟨Z1151,Z4732,(R Z7635 u88 88),Z1151⟩,⟨Z1861,Z5237,Z1861,Z1861⟩,⟨Z2626,(R Z6130 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3495,Z7154,(R (R Z296 u72 72) u86 86)⟩,⟨Z1315,(R (R Z4831 u8 8) u72 72),Z7727,Z1315⟩,⟨Z2000,(R Z5358 u112 112),Z2000,Z2000⟩,⟨Z2772,Z6430,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z3713,Z7417,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1471,(R (R (R Z4896 u8 8) u72 72) u112 112),Z1471,Z1471⟩,⟨(R u43 Z2213 43),Z5595,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,Z6638,Z2880,Z2880⟩⟩,⟨⟨(R Z988 u81 81),Z3884,(R Z7526 u92 92),(R Z988 u81 81)⟩,⟨Z1616,(R (R Z5138 u78 78) u93 93),Z1616,Z1616⟩,⟨(R u109 Z2360 109),(R (R Z5744 u93 93) u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3073 u64 64),Z6872,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3301,Z7003,(R u1 Z91 1)⟩,⟨Z1185,(R (R (R Z4767 u8 8) u72 72) u78 78),(R Z7654 u88 88),Z1185⟩,⟨Z1889,Z5256,Z1889,Z1889⟩,⟨Z2659,Z6300,Z2659,Z2659⟩⟩,⟨⟨Z345,Z3563,Z7218,Z345⟩,⟨Z1339,(R (R Z4847 u8 8) u72 72),(R Z7757 u92 92),Z1339⟩,⟨Z2043,(R Z5392 u112 112),Z2043,Z2043⟩,⟨Z2809,(R Z6474 u88 88),Z2809,Z2809⟩⟩,⟨⟨Z750,Z3763,(R Z7434 u92 92),Z750⟩,⟨(R u22 Z1527 22),(R Z5069 u78 78),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u107 Z2238 107),(R Z5620 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,Z6713,Z2952,Z2952⟩⟩,⟨⟨Z1004,(R (R Z4016 u8 8) u72 72),Z7561,Z1004⟩,⟨(R u16 Z1642 16),(R Z5156 u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2497 49),(R Z5782 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3105,Z6906,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3327,Z7031,(R (R Z163 u8 8) u12 12)⟩,⟨(R u22 Z1203 22),(R (R Z4785 u8 8) u72 72),(R Z7674 u88 88),(R u22 Z1203 22)⟩,⟨Z1953,Z5275,Z1953,Z1953⟩,⟨Z2675,Z6334,Z2675,Z2675⟩⟩,⟨⟨Z477,Z3608,Z7246,Z477⟩,⟨Z1362,(R (R (R Z4863 u8 8) u72 72) u112 112),Z7782,Z1362⟩,⟨(R Z2072 u8 8),(R Z5516 u112 112),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2831,(R Z6530 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z883,Z3824,Z7456,Z883⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5102 u78 78),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5643 u112 112),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2983,(R Z6794 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u22 Z1044 22),(R Z4156 u78 78),Z7584,(R u22 Z1044 22)⟩,⟨Z1756,(R Z5177 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z5863 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3183,Z6942,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3207,Z6966,(R u65 Z24 65)⟩,⟨(R u22 Z1107 22),(R Z4604 u112 112),Z7614,(R u22 Z1107 22)⟩,⟨(R u107 Z1828 107),Z5222,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2586 49),Z6058,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3417,(R Z7111 u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z4819 u8 8) u72 72),Z7701,(R (R Z1302 u81 81) u93 93)⟩,⟨Z1987,Z5328,Z1987,Z1987⟩,⟨Z2731,(R Z6398 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3680,(R Z7399 u88 88),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1417,(R (R Z4883 u8 8) u72 72),Z7834,Z1417⟩,⟨Z2178,(R Z5567 u112 112),Z2178,Z2178⟩,⟨(R Z2862 u64 64),Z6590,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z968,Z3868,(R Z7500 u64 64),Z968⟩,⟨Z1589,(R Z5124 u78 78),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z5705,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3028 107),(R Z6842 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3252,(R Z6982 u92 92),(R u1 Z45 1)⟩,⟨Z1155,(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z7641 u88 88),Z1155⟩,⟨Z1870,Z5243,Z1870,Z1870⟩,⟨Z2637,Z6154,Z2637,Z2637⟩⟩,⟨⟨Z300,Z3501,Z7189,Z300⟩,⟨Z1319,(R (R Z4835 u8 8) u72 72),(R Z7733 u92 92),Z1319⟩,⟨Z2017,(R (R Z5368 u93 93) u112 112),Z2017,Z2017⟩,⟨(R Z2782 u86 86),Z6442,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u45 Z628 45),Z3721,Z7421,(R u45 Z628 45)⟩,⟨Z1489,(R (R Z4900 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u43 Z2224 43),(R Z5600 u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u88 88),Z6660,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z992,(R (R (R Z3979 u8 8) u72 72) u78 78),Z7534,Z992⟩,⟨(R Z1620 u93 93),(R (R (R Z5143 u78 78) u93 93) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5755,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3078 u64 64),Z6886,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3311 u112 112),Z7007,(R u1 Z102 1)⟩,⟨Z1189,(R (R Z4772 u8 8) u72 72),(R Z7658 u88 88),Z1189⟩,⟨(R u45 Z1899 45),(R Z5260 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2663,Z6306,Z2663,Z2663⟩⟩,⟨⟨(R Z349 u72 72),Z3574,(R Z7227 u88 88),(R Z349 u72 72)⟩,⟨Z1343,(R (R (R Z4851 u8 8) u72 72) u93 93),(R Z7763 u92 92),Z1343⟩,⟨Z2048,(R Z5403 u112 112),Z2048,Z2048⟩,⟨Z2815,(R Z6482 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z773 u80 80),Z3771,Z7442,(R Z773 u80 80)⟩,⟨Z1531,(R Z5074 u78 78),Z1531,Z1531⟩,⟨Z2242,Z5625,Z2242,Z2242⟩,⟨Z2962,(R Z6721 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z1008,(R (R (R Z4029 u8 8) u72 72) u112 112),(R (R Z7568 u88 88) u92 92),Z1008⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5161 u78 78),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),Z5789,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3134 109),Z6913,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3352,(R Z7036 u64 64),(R (R Z167 u8 8) u12 12)⟩,⟨Z1210,(R (R Z4789 u8 8) u72 72),(R Z7680 u88 88),Z1210⟩,⟨Z1962,Z5283,Z1962,Z1962⟩,⟨Z2679,Z6344,Z2679,Z2679⟩⟩,⟨⟨Z484,Z3618,(R Z7255 u92 92),Z484⟩,⟨Z1366,(R (R Z4867 u8 8) u72 72),(R Z7790 u64 64),Z1366⟩,⟨Z2081,Z5522,Z2081,Z2081⟩,⟨Z2836,(R Z6542 u92 92),Z2836,Z2836⟩⟩,⟨⟨Z924,Z3828,(R Z7460 u64 64),Z924⟩,⟨Z1573,(R Z5106 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z5647,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2987,Z6801,Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z4184 u78 78),(R Z7589 u92 92),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1771,(R Z5181 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R Z5981 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3188,Z6946,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3211,(R Z6970 u64 64),(R u65 Z30 65)⟩,⟨(R u22 Z1111 22),Z4648,Z7624,(R u22 Z1111 22)⟩,⟨Z1843,Z5226,Z1843,Z1843⟩,⟨(R u113 Z2602 113),Z6068,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3456,Z7119,(R u65 Z237 65)⟩,⟨Z1307,(R (R Z4823 u8 8) u72 72),Z7708,Z1307⟩,⟨Z1991,Z5336,Z1991,Z1991⟩,⟨(R u22 Z2749 22),Z6406,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 Z557 107),Z3689,Z7406,(R u107 Z557 107)⟩,⟨Z1424,(R (R Z4888 u8 8) u72 72),Z7843,Z1424⟩,⟨Z2201,(R Z5578 u112 112),Z2201,Z2201⟩,⟨Z2867,(R Z6598 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z972,Z3876,(R Z7506 u88 88),Z972⟩,⟨Z1597,(R Z5128 u78 78),Z1597,Z1597⟩,⟨(R u45 Z2332 45),(R Z5714 u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3037 107),Z6851,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3262,(R Z6991 u64 64),(R u65 Z65 65)⟩,⟨Z1160,(R (R (R Z4759 u8 8) u72 72) u78 78),(R (R Z7646 u88 88) u92 92),Z1160⟩,⟨Z1878,(R Z5247 u93 93),Z1878,Z1878⟩,⟨Z2646,Z6178,Z2646,Z2646⟩⟩,⟨⟨(R Z321 u8 8),Z3527,Z7193,(R Z321 u8 8)⟩,⟨Z1323,(R (R Z4839 u8 8) u72 72),(R Z7739 u92 92),Z1323⟩,⟨Z2022,(R Z5377 u112 112),Z2022,Z2022⟩,⟨(R Z2786 u86 86),(R (R Z6454 u88 88) u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3737,(R Z7425 u88 88),(R (R Z665 u78 78) u93 93)⟩,⟨Z1519,(R Z5057 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2228 107),(R Z5606 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R Z6686 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z996,(R (R Z3988 u8 8) u72 72),(R Z7538 u64 64),Z996⟩,⟨Z1625,(R (R Z5147 u78 78) u93 93),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5769 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3089,Z6892,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3316 u112 112),Z7018,(R u65 Z118 65)⟩,⟨Z1193,(R (R Z4776 u8 8) u72 72),(R Z7664 u88 88),Z1193⟩,⟨(R u109 Z1925 109),(R Z5264 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2667,Z6314,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z417 1),Z3582,(R Z7233 u88 88),(R u1 Z417 1)⟩,⟨Z1353,(R (R (R Z4855 u8 8) u72 72) u93 93),Z7769,Z1353⟩,⟨Z2052,Z5413,Z2052,Z2052⟩,⟨Z2819,(R Z6494 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z780 16),Z3794,(R Z7447 u92 92),(R u16 Z780 16)⟩,⟨Z1535,(R Z5078 u78 78),Z1535,Z1535⟩,⟨(R u43 Z2247 43),Z5630,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2970,(R Z6736 u88 88),Z2970,Z2970⟩⟩,⟨⟨Z1025,(R (R Z4040 u8 8) u72 72),(R Z7572 u88 88),Z1025⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5167 u78 78) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),Z5819,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),Z6933,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3359,(R Z7083 u88 88),(R u76 Z181 76)⟩,⟨Z1219,(R (R Z4793 u8 8) u72 72),(R (R Z7684 u64 64) u88 88),Z1219⟩,⟨Z1970,Z5291,Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z6353 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z495,Z3635,Z7263,Z495⟩,⟨Z1382,(R (R (R Z4871 u8 8) u72 72) u112 112),Z7794,Z1382⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5532 u93 93),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2840,(R Z6556 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z3842,Z7477,(R (R Z931 u81 81) u86 86)⟩,⟨Z1577,(R Z5111 u78 78),Z1577,Z1577⟩,⟨(R u109 Z2314 109),(R Z5661 u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,Z6813,Z2991,Z2991⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),Z4224,Z7597,(R (R Z1094 u81 81) u93 93)⟩,⟨Z1778,(R (R Z5186 u78 78) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3195,Z6952,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3200,(R Z6959 u88 88),(R u1 Z5 1)⟩,⟨(R u22 Z1100 22),(R Z4452 u112 112),Z7602,(R u22 Z1100 22)⟩,⟨Z1784,(R Z5191 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6042,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3382,(R Z7095 u88 88),Z194⟩,⟨Z1267,(R (R Z4798 u8 8) u72 72),(R Z7689 u92 92),Z1267⟩,⟨Z1980,(R Z5303 u112 112),Z1980,Z1980⟩,⟨(R u113 Z2713 113),(R Z6364 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3656,Z7285,(R Z510 u78 78)⟩,⟨(R Z1407 u92 92),(R (R Z4876 u8 8) u72 72),Z7813,(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5546 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,Z6574,Z2847,Z2847⟩⟩,⟨⟨Z941,Z3858,(R Z7487 u64 64),Z941⟩,⟨Z1582,(R (R Z5116 u78 78) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2321 109),Z5671,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2996,(R Z6823 u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3237,(R Z6975 u88 88),(R u1 Z37 1)⟩,⟨(R u22 Z1119 22),(R Z4700 u112 112),(R Z7632 u64 64),(R u22 Z1119 22)⟩,⟨Z1856,Z5233,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6110,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3488,Z7142,(R Z269 u8 8)⟩,⟨Z1312,(R (R Z4828 u8 8) u72 72),Z7723,Z1312⟩,⟨Z1996,Z5349,Z1996,Z1996⟩,⟨Z2763,Z6422,Z2763,Z2763⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3707,(R Z7413 u92 92),(R (R u76 Z613 76) u80 80)⟩,⟨Z1435,(R (R Z4893 u8 8) u72 72),Z1435,Z1435⟩,⟨Z2206,Z5586,Z2206,Z2206⟩,⟨Z2874,Z6622,Z2874,Z2874⟩⟩,⟨⟨(R Z984 u81 81),Z3881,Z7513,(R Z984 u81 81)⟩,⟨Z1607,(R Z5135 u78 78),Z1607,Z1607⟩,⟨(R u45 Z2337 45),(R (R Z5733 u93 93) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3047,Z6869,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3295,(R (R Z7000 u64 64) u92 92),(R u65 Z70 65)⟩,⟨Z1167,(R (R (R Z4764 u8 8) u72 72) u78 78),(R (R (R Z7651 u64 64) u88 88) u92 92),Z1167⟩,⟨Z1886,(R Z5253 u112 112),Z1886,Z1886⟩,⟨Z2652,Z6218,Z2652,Z2652⟩⟩,⟨⟨Z342,Z3553,(R Z7215 u88 88),Z342⟩,⟨Z1330,(R (R (R Z4844 u8 8) u72 72) u112 112),(R (R Z7753 u64 64) u92 92),Z1330⟩,⟨Z2035,Z5388,Z2035,Z2035⟩,⟨Z2797,(R Z6466 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z696,Z3760,(R Z7431 u88 88),Z696⟩,⟨(R u22 Z1524 22),(R Z5063 u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2234 107),Z5617,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z6708 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z1001,(R (R Z4009 u8 8) u72 72),Z7553,Z1001⟩,⟨Z1636,(R Z5153 u78 78),Z1636,Z1636⟩,⟨(R u49 Z2490 49),(R Z5779 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3102 u92 92),Z6903,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,Z3324,(R Z7026 u64 64),Z139⟩,⟨(R Z1198 u88 88),(R (R Z4781 u8 8) u72 72),(R Z7670 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,(R Z5272 u112 112),Z1943,Z1943⟩,⟨Z2672,Z6326,Z2672,Z2672⟩⟩,⟨⟨Z455,Z3593,(R Z7238 u92 92),Z455⟩,⟨(R Z1359 u92 92),(R (R Z4860 u8 8) u72 72),(R Z7775 u64 64),(R Z1359 u92 92)⟩,⟨Z2061,Z5512,Z2061,Z2061⟩,⟨Z2827,Z6520,Z2827,Z2827⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3820,Z7453,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1558,(R Z5085 u78 78),Z1558,Z1558⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5640,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2978,Z6787,Z2978,Z2978⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z4144 u78 78),(R (R Z7577 u64 64) u88 88),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1742,(R (R Z5173 u78 78) u112 112),Z1742,Z1742⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5855 u112 112),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3180 u64 64),Z6938,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3204,Z6963,(R u65 Z20 65)⟩,⟨(R u22 Z1104 22),(R (R Z4536 u93 93) u112 112),Z7608,(R u22 Z1104 22)⟩,⟨(R u107 Z1818 107),(R Z5203 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6052,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3390,(R Z7106 u64 64),(R u65 Z221 65)⟩,⟨Z1284,(R (R Z4816 u8 8) u72 72),(R (R Z7696 u64 64) u92 92),Z1284⟩,⟨Z1984,Z5308,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z6384,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3670,(R Z7289 u64 64),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1411 u92 92),(R (R Z4880 u8 8) u72 72),(R Z7826 u64 64),(R Z1411 u92 92)⟩,⟨Z2175,Z5556,Z2175,Z2175⟩,⟨Z2856,Z6584,Z2856,Z2856⟩⟩,⟨⟨Z959,Z3863,Z7492,Z959⟩,⟨Z1586,(R Z5121 u78 78),Z1586,Z1586⟩,⟨(R u109 Z2325 109),(R Z5699 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3005 43),(R (R Z6828 u64 64) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3244,(R Z6979 u88 88),(R u1 Z41 1)⟩,⟨Z1152,(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z7638 u88 88),Z1152⟩,⟨Z1862,Z5238,Z1862,Z1862⟩,⟨Z2628,Z6134,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3496,Z7159,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1316,(R (R Z4832 u8 8) u72 72),Z7728,Z1316⟩,⟨Z2006,Z5360,Z2006,Z2006⟩,⟨Z2774,Z6434,Z2774,Z2774⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3715,Z7418,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1477,(R (R (R Z4897 u8 8) u72 72) u112 112),Z1477,Z1477⟩,⟨(R u43 Z2214 43),Z5597,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2883,Z6654,Z2883,Z2883⟩⟩,⟨⟨Z989,Z3885,(R Z7527 u92 92),Z989⟩,⟨Z1617,(R (R Z5139 u78 78) u93 93),Z1617,Z1617⟩,⟨(R u109 Z2361 109),(R (R Z5745 u93 93) u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3074 u64 64),(R Z6873 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3303,Z7004,(R u1 Z99 1)⟩,⟨Z1186,(R (R Z4768 u8 8) u72 72),(R Z7655 u88 88),Z1186⟩,⟨Z1890,Z5257,Z1890,Z1890⟩,⟨Z2660,(R Z6301 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z346,Z3566,Z7223,Z346⟩,⟨Z1340,(R (R Z4848 u8 8) u72 72),(R Z7759 u92 92),Z1340⟩,⟨Z2044,Z5397,Z2044,Z2044⟩,⟨Z2810,(R Z6476 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z762,Z3764,Z7435,Z762⟩,⟨(R u22 Z1528 22),(R Z5070 u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2239 107),Z5621,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,Z6717,Z2958,Z2958⟩⟩,⟨⟨Z1005,(R (R Z4020 u8 8) u72 72),(R Z7563 u64 64),Z1005⟩,⟨(R Z1647 u64 64),(R Z5157 u78 78),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2498 49),Z5783,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u45 Z3108 45),(R Z6907 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3328,Z7032,(R Z164 u8 8)⟩,⟨(R u22 Z1205 22),(R (R Z4786 u8 8) u72 72),(R Z7675 u88 88),(R u22 Z1205 22)⟩,⟨Z1955,Z5277,Z1955,Z1955⟩,⟨Z2676,Z6336,Z2676,Z2676⟩⟩,⟨⟨Z478,Z3613,(R Z7247 u64 64),Z478⟩,⟨Z1363,(R (R Z4864 u8 8) u72 72),Z7783,Z1363⟩,⟨(R Z2073 u8 8),Z5518,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2833,(R Z6534 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u22 Z894 22),Z3825,Z7457,(R u22 Z894 22)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5103 u78 78),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2299 45),(R Z5644 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R Z6796 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u22 Z1050 22),(R Z4168 u78 78),Z7586,(R u22 Z1050 22)⟩,⟨Z1768,(R (R Z5178 u78 78) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z5869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3184 u64 64),Z6943,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3208,Z6967,(R u65 Z25 65)⟩,⟨(R u22 Z1108 22),Z4636,(R Z7617 u64 64),(R u22 Z1108 22)⟩,⟨(R u107 Z1830 107),Z5223,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2587 49),(R Z6062 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3418,(R Z7112 u88 88),(R u65 Z231 65)⟩,⟨(R Z1304 u81 81),(R (R Z4820 u8 8) u72 72),Z7702,(R Z1304 u81 81)⟩,⟨Z1988,(R Z5329 u93 93),Z1988,Z1988⟩,⟨Z2734,(R Z6401 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z551 107),Z3683,(R Z7401 u92 92),(R u107 Z551 107)⟩,⟨Z1418,(R (R (R Z4884 u8 8) u72 72) u112 112),Z7835,Z1418⟩,⟨Z2195,(R Z5572 u112 112),Z2195,Z2195⟩,⟨(R Z2864 u64 64),Z6592,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z969,Z3873,(R (R Z7502 u88 88) u92 92),Z969⟩,⟨Z1590,(R Z5125 u78 78),Z1590,Z1590⟩,⟨Z2329,(R Z5708 u93 93),Z2329,Z2329⟩,⟨(R u107 Z3031 107),(R Z6843 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3258,Z6983,(R u65 Z62 65)⟩,⟨Z1156,(R (R (R Z4756 u8 8) u72 72) u78 78),(R (R Z7642 u64 64) u88 88),Z1156⟩,⟨Z1873,Z5244,Z1873,Z1873⟩,⟨Z2642,Z6156,Z2642,Z2642⟩⟩,⟨⟨Z314,Z3503,(R Z7190 u88 88),Z314⟩,⟨Z1320,(R (R Z4836 u8 8) u72 72),(R Z7735 u92 92),Z1320⟩,⟨Z2018,(R Z5372 u93 93),Z2018,Z2018⟩,⟨(R Z2783 u86 86),(R Z6446 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u45 Z634 45),Z3722,(R Z7422 u64 64),(R u45 Z634 45)⟩,⟨Z1490,(R (R Z4901 u8 8) u72 72),Z1490,Z1490⟩,⟨(R u43 Z2225 43),(R Z5602 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u88 88),Z6662,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z993,(R (R (R Z3980 u8 8) u72 72) u78 78),Z7535,Z993⟩,⟨(R Z1621 u93 93),(R (R Z5144 u78 78) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5756 u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3079,Z6887,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3313 u112 112),(R Z7008 u64 64),(R u1 Z104 1)⟩,⟨Z1190,(R (R (R Z4773 u8 8) u72 72) u93 93),(R (R Z7659 u64 64) u88 88),Z1190⟩,⟨Z1913,(R Z5261 u93 93),Z1913,Z1913⟩,⟨Z2664,Z6308,Z2664,Z2664⟩⟩,⟨⟨(R Z350 u72 72),Z3575,(R (R Z7228 u88 88) u92 92),(R Z350 u72 72)⟩,⟨Z1350,(R (R (R Z4852 u8 8) u72 72) u93 93),(R Z7764 u92 92),Z1350⟩,⟨Z2049,Z5404,Z2049,Z2049⟩,⟨Z2816,(R Z6484 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R Z774 u80 80),Z3773,(R Z7443 u64 64),(R Z774 u80 80)⟩,⟨Z1532,(R Z5075 u78 78),Z1532,Z1532⟩,⟨(R u43 Z2243 43),Z5626,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,Z6725,Z2963,Z2963⟩⟩,⟨⟨Z1009,(R (R (R Z4031 u8 8) u72 72) u112 112),(R Z7569 u88 88),Z1009⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5162 u78 78),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2508 113),Z5792,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3137 109),Z6915,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3353,(R Z7070 u88 88),(R u76 Z175 76)⟩,⟨(R u22 Z1212 22),(R (R Z4790 u8 8) u72 72),(R (R Z7681 u64 64) u88 88),(R u22 Z1212 22)⟩,⟨Z1964,Z5284,Z1964,Z1964⟩,⟨Z2680,(R Z6346 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R Z485 u12 12),Z3619,(R (R Z7256 u64 64) u92 92),(R Z485 u12 12)⟩,⟨Z1369,(R (R Z4868 u8 8) u72 72),Z7791,Z1369⟩,⟨Z2087,(R Z5527 u112 112),Z2087,Z2087⟩,⟨Z2837,(R Z6550 u92 92),Z2837,Z2837⟩⟩,⟨⟨Z925,Z3829,Z7464,Z925⟩,⟨Z1574,(R Z5108 u78 78),Z1574,Z1574⟩,⟨(R u45 Z2311 45),Z5648,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2988,Z6802,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z4188 u78 78),(R Z7593 u92 92),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1774,(R (R Z5183 u78 78) u112 112),Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z5990 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3189,(R Z6947 u88 88),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),(R Z6971 u88 88),(R u65 Z32 65)⟩,⟨(R u22 Z1112 22),(R Z4656 u112 112),(R Z7626 u64 64),(R u22 Z1112 22)⟩,⟨Z1849,Z5227,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6074,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3458,Z7125,(R u65 Z239 65)⟩,⟨Z1308,(R (R Z4824 u8 8) u72 72),Z7709,Z1308⟩,⟨Z1992,Z5339,Z1992,Z1992⟩,⟨(R u22 Z2750 22),(R Z6410 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 Z558 107),Z3690,Z7407,(R u107 Z558 107)⟩,⟨Z1426,(R (R (R Z4889 u8 8) u72 72) u112 112),(R Z7851 u64 64),Z1426⟩,⟨Z2202,(R Z5579 u112 112),Z2202,Z2202⟩,⟨Z2868,(R Z6599 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z979,Z3877,(R Z7507 u88 88),Z979⟩,⟨Z1603,(R Z5129 u78 78),Z1603,Z1603⟩,⟨(R u45 Z2333 45),(R Z5715 u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3041 107),Z6852,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3263,(R Z6992 u92 92),(R u65 Z66 65)⟩,⟨Z1161,(R (R (R Z4760 u8 8) u72 72) u78 78),(R (R Z7647 u88 88) u92 92),Z1161⟩,⟨Z1879,Z5248,Z1879,Z1879⟩,⟨Z2648,Z6182,Z2648,Z2648⟩⟩,⟨⟨(R Z323 u8 8),Z3533,Z7198,(R Z323 u8 8)⟩,⟨Z1324,(R (R Z4840 u8 8) u72 72),(R (R Z7740 u64 64) u92 92),Z1324⟩,⟨Z2028,Z5378,Z2028,Z2028⟩,⟨Z2787,(R (R Z6456 u88 88) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z682 16),Z3739,(R Z7426 u88 88),(R u16 Z682 16)⟩,⟨Z1520,(R Z5059 u78 78),Z1520,Z1520⟩,⟨(R u107 Z2229 107),Z5611,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z6688 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z997,(R (R Z3996 u8 8) u72 72),Z7543,Z997⟩,⟨(R u16 Z1628 16),(R Z5148 u78 78),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5770,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3090,Z6894,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z7019,(R u65 Z126 65)⟩,⟨Z1194,(R (R Z4777 u8 8) u72 72),(R Z7665 u88 88),Z1194⟩,⟨(R u109 Z1930 109),(R Z5265 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,Z6316,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z437 65),Z3585,(R Z7234 u88 88),(R u65 Z437 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z4856 u8 8) u72 72) u93 93),Z7770,(R Z1354 u92 92)⟩,⟨Z2054,Z5414,Z2054,Z2054⟩,⟨Z2820,(R Z6496 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z781 16),Z3799,(R Z7448 u92 92),(R u16 Z781 16)⟩,⟨(R u22 Z1536 22),(R Z5079 u78 78),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u43 Z2248 43),Z5631,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2971,Z6744,Z2971,Z2971⟩⟩,⟨⟨Z1031,(R (R Z4044 u8 8) u72 72),(R Z7573 u88 88),Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5168 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5829 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3153 u93 93),(R Z6934 u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3372,Z7086,(R u76 Z182 76)⟩,⟨(R Z1226 u8 8),(R (R (R Z4794 u8 8) u72 72) u112 112),(R Z7685 u88 88),(R Z1226 u8 8)⟩,⟨Z1972,Z5296,Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z6354 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z499 76),Z3637,Z7278,(R u76 Z499 76)⟩,⟨Z1383,(R (R Z4872 u8 8) u72 72),(R Z7795 u64 64),Z1383⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z5537 u93 93) u112 112),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2841,(R Z6562 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z3843,(R Z7478 u64 64),(R (R Z932 u81 81) u86 86)⟩,⟨Z1578,(R Z5112 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z5662 u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z6814,Z2992,Z2992⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4236 u112 112),Z7598,(R u22 Z1096 22)⟩,⟨Z1779,(R Z5187 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6010,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3196,Z6953,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3201,Z6960,(R u1 Z9 1)⟩,⟨(R u22 Z1101 22),Z4476,Z7603,(R u22 Z1101 22)⟩,⟨(R u43 Z1789 43),(R Z5192 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6044,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3384,Z7098,(R u1 Z195 1)⟩,⟨Z1276,(R (R Z4813 u8 8) u72 72),(R Z7691 u92 92),Z1276⟩,⟨Z1981,(R Z5304 u112 112),Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z6366,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3661,(R Z7286 u64 64),Z512⟩,⟨(R Z1408 u92 92),(R (R Z4877 u8 8) u72 72),Z7818,(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5547,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,Z6578,Z2850,Z2850⟩⟩,⟨⟨Z944,Z3859,(R Z7488 u64 64),Z944⟩,⟨Z1583,(R Z5117 u78 78),Z1583,Z1583⟩,⟨(R u109 Z2322 109),(R Z5682 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,(R Z6824 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3238,(R Z6976 u88 88),(R u1 Z38 1)⟩,⟨Z1148,(R Z4704 u112 112),(R (R Z7633 u88 88) u92 92),Z1148⟩,⟨Z1858,Z5235,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3489,Z7143,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1313,(R (R Z4829 u8 8) u72 72),Z7724,Z1313⟩,⟨Z1997,(R Z5352 u93 93),Z1997,Z1997⟩,⟨Z2768,Z6426,Z2768,Z2768⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z3708,Z7414,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R Z1437 u12 12),(R (R (R Z4894 u8 8) u72 72) u112 112),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u43 Z2210 43),(R Z5587 u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2877,(R Z6626 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z985 u81 81),Z3882,(R Z7522 u92 92),(R Z985 u81 81)⟩,⟨Z1608,(R Z5136 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2338 45),(R Z5734 u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3052,Z6870,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3297,Z7001,(R u65 Z71 65)⟩,⟨Z1170,(R (R (R Z4765 u8 8) u72 72) u78 78),(R Z7652 u88 88),Z1170⟩,⟨Z1887,Z5254,Z1887,Z1887⟩,⟨Z2653,Z6294,Z2653,Z2653⟩⟩,⟨⟨Z343,Z3555,Z7216,Z343⟩,⟨Z1332,(R (R Z4845 u8 8) u72 72),(R Z7754 u92 92),Z1332⟩,⟨Z2038,Z5390,Z2038,Z2038⟩,⟨Z2801,(R Z6470 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z724,Z3761,(R Z7432 u88 88),Z724⟩,⟨Z1525,(R Z5064 u78 78),Z1525,Z1525⟩,⟨(R u107 Z2236 107),Z5618,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R Z6710 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z1002,(R (R Z4011 u8 8) u72 72),Z7557,Z1002⟩,⟨(R u16 Z1637 16),(R Z5154 u78 78),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2495 49),(R Z5780 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3103 u92 92),Z6904,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z141,Z3325,Z7027,Z141⟩,⟨(R Z1199 u88 88),(R (R Z4782 u8 8) u72 72),(R (R Z7672 u64 64) u88 88),(R Z1199 u88 88)⟩,⟨Z1944,Z5273,Z1944,Z1944⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨Z459,Z3595,Z7239,Z459⟩,⟨Z1360,(R (R Z4861 u8 8) u72 72),Z7778,Z1360⟩,⟨Z2063,Z5513,Z2063,Z2063⟩,⟨Z2828,Z6526,Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3821,Z7454,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5086 u78 78),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u107 Z2276 107),Z5641,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2979,Z6788,Z2979,Z2979⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z4148 u78 78) u93 93),(R Z7578 u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1754,(R Z5174 u78 78),Z1754,Z1754⟩,⟨Z2522,Z5857,Z2522,Z2522⟩,⟨(R Z3181 u64 64),Z6940,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3205,Z6964,(R u65 Z21 65)⟩,⟨(R u22 Z1105 22),Z4580,Z7609,(R u22 Z1105 22)⟩,⟨(R u107 Z1819 107),Z5204,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6054 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3413,(R (R Z7108 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1296,(R (R Z4817 u8 8) u72 72),Z7697,Z1296⟩,⟨Z1985,Z5309,Z1985,Z1985⟩,⟨(R u113 Z2725 113),Z6386,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3671,(R Z7292 u64 64),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1414,(R (R Z4881 u8 8) u72 72),Z7827,Z1414⟩,⟨Z2176,(R Z5561 u112 112),Z2176,Z2176⟩,⟨Z2859,Z6586,Z2859,Z2859⟩⟩,⟨⟨Z960,Z3864,Z7493,Z960⟩,⟨Z1587,(R (R Z5122 u78 78) u112 112),Z1587,Z1587⟩,⟨(R u109 Z2326 109),(R Z5700 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3009 43),Z6833,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3246,(R Z6980 u88 88),(R u1 Z42 1)⟩,⟨Z1153,(R (R (R Z4752 u8 8) u72 72) u78 78),(R Z7639 u88 88),Z1153⟩,⟨Z1864,Z5240,Z1864,Z1864⟩,⟨Z2634,Z6138,Z2634,Z2634⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3498,Z7167,(R (R Z298 u78 78) u86 86)⟩,⟨Z1317,(R (R (R Z4833 u8 8) u72 72) u112 112),(R Z7729 u64 64),Z1317⟩,⟨Z2009,Z5362,Z2009,Z2009⟩,⟨Z2777,Z6438,Z2777,Z2777⟩⟩,⟨⟨Z618,Z3716,Z7419,Z618⟩,⟨Z1487,(R (R Z4898 u8 8) u72 72),Z1487,Z1487⟩,⟨(R u43 Z2216 43),(R Z5598 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2888 u88 88),Z6656,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z990,Z3886,(R (R Z7530 u64 64) u92 92),Z990⟩,⟨Z1618,(R (R Z5140 u78 78) u93 93),Z1618,Z1618⟩,⟨(R u109 Z2363 109),(R (R Z5746 u93 93) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3075 u64 64),Z6878,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3305,Z7005,(R u1 Z100 1)⟩,⟨Z1187,(R (R Z4770 u8 8) u72 72),(R Z7656 u88 88),Z1187⟩,⟨(R u45 Z1892 45),(R Z5258 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R Z6302 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z347 u72 72),Z3569,Z7225,(R Z347 u72 72)⟩,⟨Z1341,(R (R (R Z4849 u8 8) u72 72) u93 93),(R Z7760 u92 92),Z1341⟩,⟨Z2046,Z5399,Z2046,Z2046⟩,⟨Z2811,(R Z6478 u88 88),Z2811,Z2811⟩⟩,⟨⟨Z764,Z3765,Z7438,Z764⟩,⟨Z1529,(R Z5071 u78 78),Z1529,Z1529⟩,⟨(R u107 Z2240 107),Z5623,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2959,Z6718,Z2959,Z2959⟩⟩,⟨⟨Z1006,(R (R Z4024 u8 8) u72 72),(R Z7565 u64 64),Z1006⟩,⟨Z1655,(R Z5158 u78 78),Z1655,Z1655⟩,⟨(R u49 Z2505 49),Z5785,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3115 45),Z6908,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3337,(R Z7033 u64 64),(R Z165 u12 12)⟩,⟨Z1206,(R (R Z4787 u8 8) u72 72),(R Z7678 u88 88),Z1206⟩,⟨Z1956,Z5279,Z1956,Z1956⟩,⟨Z2677,Z6338,Z2677,Z2677⟩⟩,⟨⟨(R Z480 u12 12),Z3614,(R Z7248 u92 92),(R Z480 u12 12)⟩,⟨Z1364,(R (R Z4865 u8 8) u72 72),(R Z7786 u64 64),Z1364⟩,⟨Z2076,Z5519,Z2076,Z2076⟩,⟨Z2834,(R Z6538 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z907,Z3826,Z7458,Z907⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5104 u78 78) u93 93),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2300 45),(R Z5645 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,Z6797,Z2985,Z2985⟩⟩,⟨⟨(R u22 Z1051 22),(R (R Z4172 u78 78) u112 112),(R Z7587 u64 64),(R u22 Z1051 22)⟩,⟨Z1769,(R Z5179 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2526 49),Z5970,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3185,Z6944,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3209,Z6968,(R u65 Z27 65)⟩,⟨(R u22 Z1109 22),Z4640,Z7619,(R u22 Z1109 22)⟩,⟨Z1833,(R Z5224 u93 93),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6064 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3451,(R Z7114 u88 88),(R u65 Z232 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (R Z4821 u8 8) u72 72) u112 112),Z7703,(R (R Z1305 u81 81) u93 93)⟩,⟨Z1989,Z5333,Z1989,Z1989⟩,⟨(R u22 Z2743 22),(R Z6402 u88 88),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u107 Z554 107),Z3684,Z7402,(R u107 Z554 107)⟩,⟨Z1420,(R (R Z4886 u8 8) u72 72),Z7837,Z1420⟩,⟨Z2197,Z5574,Z2197,Z2197⟩,⟨(R Z2865 u64 64),Z6594,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z970,Z3874,(R Z7503 u88 88),Z970⟩,⟨Z1591,(R Z5126 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R (R Z5712 u93 93) u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3033 107),(R (R Z6847 u64 64) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3260,Z6988,(R u65 Z63 65)⟩,⟨Z1158,(R (R (R (R Z4757 u8 8) u72 72) u78 78) u93 93),(R (R Z7643 u88 88) u92 92),Z1158⟩,⟨Z1875,Z5245,Z1875,Z1875⟩,⟨Z2643,(R Z6166 u64 64),Z2643,Z2643⟩⟩,⟨⟨Z317,Z3505,Z7191,Z317⟩,⟨Z1321,(R (R Z4837 u8 8) u72 72),(R Z7736 u92 92),Z1321⟩,⟨Z2020,Z5373,Z2020,Z2020⟩,⟨(R Z2784 u86 86),(R Z6450 u88 88),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u109 Z657 109),Z3733,(R Z7423 u88 88),(R u109 Z657 109)⟩,⟨Z1491,(R (R Z4902 u8 8) u72 72),Z1491,Z1491⟩,⟨(R u107 Z2226 107),(R (R Z5603 u93 93) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u88 88),Z6664,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z994,(R (R Z3983 u8 8) u72 72),Z7536,Z994⟩,⟨(R Z1622 u93 93),(R (R Z5145 u78 78) u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5757,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3080,Z6888,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3314 u112 112),Z7012,(R u65 Z115 65)⟩,⟨Z1191,(R (R Z4774 u8 8) u72 72),(R Z7662 u88 88),Z1191⟩,⟨(R u109 Z1918 109),(R Z5262 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,(R Z6310 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R Z351 u72 72),Z3578,(R Z7229 u88 88),(R Z351 u72 72)⟩,⟨Z1351,(R (R (R Z4853 u8 8) u72 72) u93 93),(R (R Z7765 u64 64) u92 92),Z1351⟩,⟨Z2050,Z5405,Z2050,Z2050⟩,⟨Z2817,(R Z6486 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z775 u80 80),Z3774,(R Z7444 u92 92),(R Z775 u80 80)⟩,⟨(R u22 Z1533 22),(R Z5076 u78 78),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u43 Z2244 43),(R Z5627 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,Z6727,Z2965,Z2965⟩⟩,⟨⟨Z1018,(R (R (R Z4032 u8 8) u72 72) u112 112),(R Z7570 u88 88),Z1018⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5163 u78 78),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2509 113),Z5798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3139 109),(R Z6916 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3355,Z7073,(R u76 Z176 76)⟩,⟨(R u22 Z1214 22),(R (R Z4791 u8 8) u72 72),(R Z7682 u88 88),(R u22 Z1214 22)⟩,⟨Z1965,Z5288,Z1965,Z1965⟩,⟨Z2681,(R Z6348 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z488 76),Z3620,Z7257,(R u76 Z488 76)⟩,⟨Z1371,(R (R Z4869 u8 8) u72 72),Z7792,Z1371⟩,⟨(R Z2096 u112 112),Z5529,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2838,(R Z6552 u92 92),Z2838,Z2838⟩⟩,⟨⟨Z929,Z3830,(R Z7467 u64 64),Z929⟩,⟨Z1575,(R Z5109 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z5653 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R Z6806 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),Z4208,(R Z7595 u92 92),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1775,(R (R Z5184 u78 78) u112 112),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z5994,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3191,(R Z6949 u92 92),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3234 u64 64),(R (R Z6972 u88 88) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R u22 Z1113 22),(R Z4676 u112 112),Z7627,(R u22 Z1113 22)⟩,⟨Z1850,(R Z5230 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6082,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3460,(R Z7134 u92 92),Z244⟩,⟨Z1309,(R (R Z4825 u8 8) u72 72),Z7710,Z1309⟩,⟨Z1993,Z5343,Z1993,Z1993⟩,⟨(R u22 Z2754 22),Z6414,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u76 Z593 76),Z3691,(R Z7410 u64 64),(R u76 Z593 76)⟩,⟨Z1428,(R (R Z4890 u8 8) u72 72),Z1428,Z1428⟩,⟨Z2203,(R Z5580 u112 112),Z2203,Z2203⟩,⟨Z2869,Z6610,Z2869,Z2869⟩⟩,⟨⟨Z980,Z3878,(R Z7508 u88 88),Z980⟩,⟨Z1604,(R Z5130 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z5718 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),(R Z6855 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3291,(R Z6993 u92 92),(R u65 Z67 65)⟩,⟨Z1162,(R (R (R Z4761 u8 8) u72 72) u78 78),(R (R Z7648 u88 88) u92 92),Z1162⟩,⟨Z1882,Z5249,Z1882,Z1882⟩,⟨Z2649,(R Z6186 u88 88),Z2649,Z2649⟩⟩,⟨⟨(R Z324 u8 8),Z3540,Z7200,(R Z324 u8 8)⟩,⟨Z1325,(R (R Z4841 u8 8) u72 72),(R Z7744 u92 92),Z1325⟩,⟨Z2029,Z5380,Z2029,Z2029⟩,⟨Z2789,(R Z6458 u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u16 Z683 16),Z3756,(R Z7428 u88 88),(R u16 Z683 16)⟩,⟨(R u22 Z1521 22),(R Z5060 u78 78),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2230 107),(R Z5612 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z6690,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z998,(R (R Z4000 u8 8) u72 72),Z7544,Z998⟩,⟨Z1630,(R Z5149 u78 78),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5774 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3099,Z6897,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7022,(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),(R (R Z4778 u8 8) u72 72),(R Z7667 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1931 109),(R Z5266 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2669,Z6318,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z440 65),Z3587,(R Z7235 u88 88),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z4857 u8 8) u72 72) u93 93),Z7771,(R Z1355 u92 92)⟩,⟨Z2055,Z5415,Z2055,Z2055⟩,⟨Z2821,Z6498,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z787 16),Z3800,(R Z7449 u92 92),(R u16 Z787 16)⟩,⟨(R u22 Z1537 22),(R Z5082 u78 78),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u43 Z2250 43),Z5632,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,Z6758,Z2973,Z2973⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z4048 u8 8) u72 72),(R Z7574 u88 88),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5846 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z6935,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z183,Z3373,Z7091,Z183⟩,⟨Z1254,(R (R Z4795 u8 8) u72 72),(R (R Z7686 u64 64) u88 88),Z1254⟩,⟨Z1973,(R Z5298 u112 112),Z1973,Z1973⟩,⟨(R u49 Z2700 49),(R Z6356 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u76 Z500 76),Z3639,Z7279,(R u76 Z500 76)⟩,⟨Z1385,(R (R Z4873 u8 8) u72 72),(R Z7796 u64 64),Z1385⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5539 u93 93),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2843,(R Z6564 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R Z933 u81 81),Z3848,Z7483,(R Z933 u81 81)⟩,⟨Z1579,(R Z5113 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2316 109),Z5666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R Z6817 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u22 Z1097 22),Z4240,Z7599,(R u22 Z1097 22)⟩,⟨Z1780,(R Z5188 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3197,Z6955,Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38329 ok38329)
