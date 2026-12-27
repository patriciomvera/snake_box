import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s19650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711652312329994264) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 127558315409512) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1099005860212703280) (lf 114912724033677) (lf 114912724033677)) (lf 1711436586065756252)) (node (node (lf 110511187370117) (lf 98964368424988) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059301) (lf 6272631652368769122316) (lf 103915460059301) (lf 103915460059301)) (lf 1777863) (lf 3260741)) (node (node (lf 88520417992841) (lf 810740298346299432) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 846777894947979284) (lf 134702322458773) (lf 134702322458773)) (lf 1585320401457348688) (lf 13087408144)) (node (node (lf 7969822190145161576596) (lf 12483035194) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 565315) (lf 1062939679261065252) (lf 565315) (lf 565315)) (lf 15638012073) (lf 1335420))) (node (node (node (lf 7158066364012550996100) (lf 7822230218754297856024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1004410480452206634) (lf 57727112241161) (lf 57727112241161)) (lf 100948774286038799349235726) (lf 3178765)) (node (node (lf 11476787339) (lf 786460) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 828739301008605196) (lf 16040419495) (lf 16040419495)) (lf 6510288921) (lf 3440987)) (node (node (lf 12013756563) (lf 954855488435683368) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 828755800662409258) (lf 31339638497305) (lf 31339638497305)) (lf 1925315) (lf 107212987154460)) (node (node (lf 1279038238836817932) (lf 13825212494) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167502018) (lf 8707718976887310499876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13429720636300764741676) (lf 6198817656675055681552))) (node (node (node (lf 11074183301) (lf 954846692208443416) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 1062972120760156228) (lf 128105521160357) (lf 128105521160357)) (lf 114912858317001) (lf 3359007)) (node (node (lf 112711552835717) (lf 6862963501421172195358) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816485367955) (lf 765699907113009166) (lf 102816485367955) (lf 102816485367955)) (lf 1810635) (lf 3178861)) (node (node (lf 810731505810817156) (lf 113261241024556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559979) (lf 828760198708920370) (lf 105016045559979) (lf 105016045559979)) (lf 6778560549) (lf 10603487262)) (node (node (lf 8191210140627843072142) (lf 1004380791356112904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 855777391849898026) (lf 40136939708425) (lf 40136939708425)) (lf 16846315699) (lf 810727104206766096))) (node (node (node (lf 40133852274697) (lf 86869874556956) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167038635) (lf 936852085713534984) (lf 129205167038635) (lf 129205167038635)) (lf 102762974726248130400632852) (lf 3391789)) (node (node (lf 113810124955787) (lf 109961766567966) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864357) (lf 9002749779680795328532) (lf 64325255864357) (lf 64325255864357)) (lf 6241820701) (lf 3441021)) (node (node (lf 1253401) (lf 113261777895476) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1099008062188847212) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 102265521143866)) (node (node (lf 88253503491431971867082756) (lf 122606285078542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 936846584397054000) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1040503) (lf 711652306021744664)))) (node (node (node (node (lf 1138821) (lf 756688306724732952) (lf 1138821) (lf 1138821)) (node (lf 15503515783) (lf 122606552743972) (lf 15503515783) (lf 15503515783)) (node (lf 121509793800333) (lf 1098981675117740082) (lf 121509793800333) (lf 121509793800333)) (lf 14093884494345342271550)) (node (node (lf 110512261243017) (lf 12482723868) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884139) (lf 846766899294666764) (lf 130304812884139) (lf 130304812884139)) (lf 1728663) (lf 3424585)) (node (node (lf 114909770817677) (lf 102265856147496) (lf 114909770817677) (lf 114909770817677)) (node (lf 9002839869819446395028) (lf 1098981673104474132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 942183) (lf 107212584484888)) (node (node (lf 1269787) (lf 12483280954) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 7010564478907416199204) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 13087260796))) (node (node (node (lf 1409392645) (lf 7379535382582227583000) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 14966816816) (lf 31338833158153) (lf 31338833158153)) (lf 8781650092566125265038) (lf 3277077)) (node (node (lf 15944059559947) (lf 1032220) (lf 15944059559947) (lf 15944059559947)) (node (lf 104465014505614) (lf 1098955282677366796) (lf 104465014505614) (lf 104465014505614)) (lf 14564368537) (lf 3440993)) (node (node (lf 46731190542357) (lf 11275305000) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515701) (lf 1044928582776586282) (lf 1515701) (lf 1515701)) (lf 1597603) (lf 107214866432028)) (node (node (lf 10478164980977407000588) (lf 14227865684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 846770199574429734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307833233580) (lf 86871082516496))) (node (node (node (lf 1006706695) (lf 83571340214296) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 846758102933078024) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 114912791199888) (lf 3490079)) (node (node (lf 918828891447050372) (lf 94568603549726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089973376486105250) (lf 765699907515662356) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1826971) (lf 3482023)) (node (node (lf 954862087250813060) (lf 116559775957036) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001394393259) (lf 103366442352696) (lf 138001394393259) (lf 138001394393259)) (lf 15638241445) (lf 107212987940894)) (node (node (lf 10805829777) (lf 122604673695752) (lf 10805829777) (lf 10805829777)) (node (lf 99135164195684672269221896) (lf 6789203553321033809962) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68727329300565) (lf 837748703850086416))) (node (node (node (lf 79791760605869319544422404) (lf 11274616860) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 666609713886167052) (lf 1417261) (lf 1417261)) (lf 9003002018649834406036) (lf 3359031)) (node (node (lf 13892706439) (lf 954849988864278558) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 846770198366470164) (lf 101716973740181) (lf 101716973740181)) (lf 14832804045) (lf 3383707)) (node (node (lf 10330573028832560988168) (lf 12080382004) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 765702099828031524) (lf 8523341855) (lf 8523341855)) (lf 16577781927) (lf 109964250021960)) (node (node (lf 99517413531813) (lf 1062972117136277518) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893197963) (lf 936849882931986480) (lf 13893197963) (lf 13893197963)) (lf 2023657) (lf 918817891967795224)))) (node (node (node (node (lf 1138823) (lf 7600833261072361553944) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1044957720103157796) (lf 31338833174565) (lf 31338833174565)) (node (lf 8117504253868195217548) (lf 1044938479991849016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3285391)) (node (node (lf 1006739467) (lf 13422362652) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 765688905688498188) (lf 130303739076749) (lf 130303739076749)) (lf 1630359) (lf 3457359)) (node (node (lf 936836693155233932) (lf 112161460944936) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228325399) (lf 828752502127525924) (lf 4228325399) (lf 4228325399)) (lf 1990885) (lf 107212585041944)) (node (node (lf 3959660571) (lf 109959485063240) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 7010591500505180471332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846282987) (lf 684626316653428752))) (node (node (node (lf 4630814725) (lf 837753101896597528) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 127558314950704) (lf 57728186064937) (lf 57728186064937)) (lf 44535523155985) (lf 3408153)) (node (node (lf 42334217805837) (lf 7527028273677414498334) (lf 42334217805837) (lf 42334217805837)) (node (lf 130854635749518) (lf 846777894411108364) (lf 130854635749518) (lf 130854635749518)) (lf 761931) (lf 3228003)) (node (node (lf 83418980840614172431630340) (lf 837764095133827116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 101165807632432) (lf 12416524441) (lf 12416524441)) (lf 7852597349) (lf 1335324)) (node (node (lf 10551960982613777399830) (lf 14228111444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302181895) (lf 8560118003799113007142) (lf 5302181895) (lf 5302181895)) (lf 1957999) (lf 756683910557270032))) (node (node (node (lf 10134560903) (lf 756691601501437980) (lf 10134560903) (lf 10134560903)) (node (lf 32438613270539) (lf 747672308155727880) (lf 32438613270539) (lf 32438613270539)) (lf 1745107) (lf 3260709)) (node (node (lf 87420906365067) (lf 810734800788160542) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 1062937482922655764) (lf 1482805) (lf 1482805)) (lf 1663131) (lf 3342709)) (node (node (lf 253975) (lf 94566456492076) (lf 253975) (lf 253975)) (node (lf 9224227824150619963546) (lf 1098979474886524984) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443547813) (lf 98966986031156)) (node (node (lf 319523) (lf 1004384090159480844) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 9002839863767970807850) (lf 114912455598217) (lf 114912455598217)) (lf 112434676543674628493180980) (lf 112159850332176))) (node (node (node (lf 92918464454791) (lf 900814488306286620) (lf 92918464454791) (lf 92918464454791)) (node (lf 24741897609229) (lf 8707529812508821061644) (lf 24741897609229) (lf 24741897609229)) (lf 729159) (lf 3522871)) (node (node (lf 9346855575561) (lf 86869740879902) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 801722100888240148) (lf 99517816152213) (lf 99517816152213)) (lf 778319) (lf 3539327)) (node (node (lf 101715631349911) (lf 12080627764) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325087) (lf 7010528450110397169700) (lf 12819325087) (lf 12819325087)) (lf 1621353597059760168) (lf 116561319805012)) (node (node (lf 125906229469349) (lf 1062972117538930708) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551710733) (lf 104466221613104) (lf 59928551710733) (lf 59928551710733)) (lf 1108019664322756792) (lf 83571205439512)))) (node (node (node (node (lf 1204363) (lf 774702707113295896) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 122608164323366) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806791) (lf 1062953978281427006) (lf 61028331806791) (lf 61028331806791)) (lf 3547567)) (node (node (lf 10403029131) (lf 13690830876) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877763674252) (lf 7231889365801174908940) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510288981) (lf 3359063)) (node (node (lf 10134659219) (lf 927833890537193512) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 765703206855852070) (lf 1515577) (lf 1515577)) (lf 1990887) (lf 13087473688)) (node (node (lf 12550660251) (lf 116561923440716) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 9002839860469435924516) (lf 125908377215173) (lf 125908377215173)) (lf 9224444023324234301610) (lf 837748699420655632))) (node (node (node (lf 13221568645) (lf 112160387203096) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1044957721445335096) (lf 92919941079177) (lf 92919941079177)) (lf 53331750395977) (lf 3391773)) (node (node (lf 112711552835723) (lf 92369580261406) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369121227708629008) (lf 1062952875548573708) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 614427) (lf 3211625)) (node (node (lf 99516071190661) (lf 900814489917128748) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 114359947362352) (lf 1531963) (lf 1531963)) (lf 7315693637) (lf 10939777052)) (node (node (lf 88521357582479) (lf 8456732768) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 8781695105466144456742) (lf 15503794375) (lf 15503794375)) (lf 131407344877774) (lf 774698307187736592))) (node (node (node (lf 13356032135) (lf 900806791724777500) (lf 13356032135) (lf 13356032135)) (node (lf 12550774955) (lf 103363220209672) (lf 12550774955) (lf 12550774955)) (lf 1744981) (lf 3326247)) (node (node (lf 10671497359) (lf 837756398552432670) (lf 10671497359) (lf 10671497359)) (node (lf 29140480991253) (lf 6789140490831622602772) (lf 29140480991253) (lf 29140480991253)) (lf 6510321741) (lf 3219847)) (node (node (lf 10268893319) (lf 837768495193604148) (lf 10268893319) (lf 10268893319)) (node (lf 12685107373) (lf 134153036365940) (lf 12685107373) (lf 12685107373)) (lf 7449927751) (lf 102265520914490)) (node (node (lf 1400995) (lf 122608164110348) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 9003056036550084984874) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547829) (lf 79173159485456))) (node (node (node (lf 84122371432581) (lf 94566456066076) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 87970325856268) (lf 59926672416805) (lf 59926672416805)) (lf 974871) (lf 3506491)) (node (node (lf 10035389073414974177288) (lf 86869875327006) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 6789203541226405904404) (lf 101716973625493) (lf 101716973625493)) (lf 1826975) (lf 810737552788455440)) (node (node (lf 101715631349897) (lf 900822188377571386) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548473) (lf 828752495148138532) (lf 1548473) (lf 1548473)) (lf 1621353596925313064) (lf 10939760736)) (node (node (lf 8412526040113757855906) (lf 122606956314666) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344237589254090412032012) (lf 134153036005424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846315707) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 90117) (lf 711652312464211992) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 130856850292846) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960662733) (lf 846777896961245234) (lf 130306960662733) (lf 130306960662733)) (lf 1711436586065690716)) (node (node (lf 92919001391241) (lf 98964502642716) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 738667307924226060) (lf 95119232770189) (lf 95119232770189)) (lf 2023641) (lf 3293509)) (node (node (lf 114908697059465) (lf 98967321215016) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 8707691946493453205524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1585320401457315920) (lf 89619862355984)) (node (node (lf 7969822186296669536392) (lf 102262903668794) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 1098968476816900132) (lf 581699) (lf 581699)) (lf 1049465172316979368) (lf 1597564))) (node (node (node (lf 1409359877) (lf 810731502253277208) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 1099000916034355242) (lf 31339370061861) (lf 31339370061861)) (lf 8781650092566125297862) (lf 3293453)) (node (node (lf 11476885643) (lf 8322285596) (lf 11476885643) (lf 11476885643)) (node (lf 12819193999) (lf 103363488645132) (lf 12819193999) (lf 12819193999)) (lf 5973286937) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 11275075624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423310975000) (lf 103365502828586) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1925283) (lf 98966985670684)) (node (node (lf 10478164980977407000588) (lf 113258019946574) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 9002866882067200196644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307900154029) (lf 6346391609265000529936))) (node (node (node (lf 13221666949) (lf 954846692342661144) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 1062977070374420584) (lf 128104447385737) (lf 128104447385737)) (lf 114912858316945) (lf 3408159)) (node (node (lf 774698310208405636) (lf 7600833264370896437278) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213615283) (lf 87970460073998) (lf 133603213615283) (lf 133603213615283)) (lf 2056413) (lf 3195245)) (node (node (lf 954846693886673028) (lf 927836089560449068) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 103366039699506) (lf 103916399648939) (lf 103916399648939)) (lf 15906709733) (lf 10940039198)) (node (node (lf 8191210140077751713934) (lf 122606285029384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 882798990016774186) (lf 57729796874309) (lf 57729796874309)) (lf 9224480056519836713138) (lf 98965710602256))) (node (node (node (lf 40134926016521) (lf 837761893560287260) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550758539) (lf 1044938476770623496) (lf 12550758539) (lf 12550758539)) (lf 134704470204565) (lf 3178801)) (node (node (lf 13892706443) (lf 900806795214782494) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 765693303735009300) (lf 64325255864341) (lf 64325255864341)) (lf 8389369933) (lf 3506557)) (node (node (lf 31337759285257) (lf 116560312827956) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341791) (lf 747687701318516772) (lf 4228341791) (lf 4228341791)) (lf 15638257831) (lf 954873085252239432)) (node (node (lf 88255274414894044227608610) (lf 122605076348942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893214411) (lf 1062947375842476080) (lf 13893214411) (lf 13893214411)) (lf 2023667) (lf 756688302966538264)))) (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 1004403882979688484) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 9003074055346641010738) (lf 130305886822541) (lf 130305886822541)) (lf 115457101795695841518534718)) (node (node (lf 6198790635083801870468) (lf 102262903357468) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 8707601870102859120652) (lf 130303739125901) (lf 130303739125901)) (lf 2023647) (lf 3244363)) (node (node (lf 114909770817673) (lf 837761897989619752) (lf 114909770817673) (lf 114909770817673)) (node (lf 9002857885867424645268) (lf 765702107344224292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 106994141370981130044981282) (lf 878288798956634136)) (node (node (lf 2080612379) (lf 112163608428616) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 8707664933691781955620) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 684626310076760080))) (node (node (node (lf 2483134469) (lf 7527109335172172431384) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 116011630624816) (lf 57728185999397) (lf 57728185999397)) (lf 8781650092016033906830) (lf 3293461)) (node (node (lf 24740957921293) (lf 8456732700) (lf 24740957921293) (lf 24740957921293)) (node (lf 130854635782310) (lf 846774595876175884) (lf 130854635782310) (lf 130854635782310)) (lf 1777865) (lf 3490145)) (node (node (lf 46732801155093) (lf 11275321384) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 1062942981286101034) (lf 101716973658265) (lf 101716973658265)) (lf 8929278100447367282850) (lf 109964249595932)) (node (node (lf 1279072873654419468) (lf 116556554829908) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 828753594659766310) (lf 1630279) (lf 1630279)) (lf 1067481769849749676) (lf 7527028265980833103888))) (node (node (node (lf 4764803079) (lf 10201563160) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 765699906710355976) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 114912791167120) (lf 3522847)) (node (node (lf 918828891648401540) (lf 774706005648179230) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1089970077883973778) (lf 87970862727188) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2056403) (lf 3195253)) (node (node (lf 1237015) (lf 954857687458938924) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 855785095008075832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443613413) (lf 13087604776)) (node (node (lf 10805780625) (lf 1004403881100640264) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147973) (lf 9002812842170206535722) (lf 128106595147973) (lf 128106595147973)) (lf 68727329169461) (lf 837748703984304144))) (node (node (node (lf 79791760605869320014209030) (lf 92367298560028) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 6567707499954620760076) (lf 26941055131685) (lf 26941055131685)) (lf 9002984002601856041108) (lf 3408183)) (node (node (lf 13892837519) (lf 116558836432926) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025331) (lf 7231889370199221420052) (lf 134702591025331) (lf 134702591025331)) (lf 14832795852) (lf 3408255)) (node (node (lf 88520954929301) (lf 98964368785460) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564859) (lf 6567806592340562624548) (lf 1564859) (lf 1564859)) (lf 15503777959) (lf 13691805772)) (node (node (lf 95119098552453) (lf 950349691261059092) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 1044936275599491120) (lf 1679437) (lf 1679437)) (lf 2007273) (lf 954846689523630104)))) (node (node (node (node (lf 1204359) (lf 7822194189957278826520) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1098994318561935396) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 1062952878501363768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293443)) (node (node (lf 2885787659) (lf 109959619084316) (lf 2885787659) (lf 2885787659)) (node (lf 846771849111306380) (lf 6567806579146423091212) (lf 846771849111306380) (lf 846771849111306380)) (lf 2023575) (lf 3391829)) (node (node (lf 936836693155233928) (lf 918826691416653864) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11437512784544570687510) (lf 103365100175396) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1876163) (lf 10200834072)) (node (node (lf 3959676955) (lf 13422805064) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 7231952429390097743908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943819) (lf 756683904920027152))) (node (node (node (lf 9463472261) (lf 837753102030815256) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 130856849883184) (lf 57727649128457) (lf 57727649128457)) (lf 53331750412361) (lf 3424537)) (node (node (lf 81000834017446539126980612) (lf 7600815249972386922526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 7674674273965792755724) (lf 26941055115281) (lf 26941055115281)) (lf 1007709) (lf 3309923)) (node (node (lf 99516071190675) (lf 102266124582956) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515689) (lf 12617777200) (lf 1515689) (lf 1515689)) (lf 7047258181) (lf 1597468)) (node (node (lf 10551960982613777399822) (lf 116556689277012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912794631) (lf 8707691956389057855526) (lf 6912794631) (lf 6912794631)) (lf 69826438324303) (lf 756683910691487760))) (node (node (node (lf 11208302727) (lf 774706000279355420) (lf 11208302727) (lf 11208302727)) (node (lf 58827831877675) (lf 6789149491433807593480) (lf 58827831877675) (lf 58827831877675)) (lf 1728707) (lf 3309861)) (node (node (lf 9731956875) (lf 98966650126366) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 6272631656766815633428) (lf 31339638579237) (lf 31339638579237)) (lf 2056347) (lf 3252619)) (node (node (lf 188423) (lf 11543740460) (lf 188423) (lf 188423)) (node (lf 9224218816401005428890) (lf 104466222415934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15369543845) (lf 107214464090164)) (node (node (lf 352291) (lf 122606285062156) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 1062952877561839658) (lf 128107668906181) (lf 128107668906181)) (lf 16443662549) (lf 113259361976336))) (node (node (node (lf 92919001325703) (lf 927836086473162780) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964965) (lf 9002677717688710758412) (lf 59926403964965) (lf 59926403964965)) (lf 974937) (lf 3277113)) (node (node (lf 26939175854093) (lf 86869875097630) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 828743699055116308) (lf 134702322573477) (lf 134702322573477)) (lf 1040479) (lf 878285499884830736)) (node (node (lf 88520954912905) (lf 98964503232564) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564861) (lf 8707628904894762926116) (lf 1564861) (lf 1564861)) (lf 13282128667113555558440) (lf 786467)) (node (node (lf 99517413499013) (lf 122606553661476) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 107764756545584) (lf 59928820162629) (lf 59928820162629)) (lf 8523849851) (lf 83571339657240)))) (node (node (node (node (lf 1597579) (lf 774702707247513624) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 122606955397162) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 1062957276816310340) (lf 61028331806735) (lf 61028331806735)) (lf 3178761)) (node (node (lf 11476770955) (lf 113256140750876) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 8707628891700623392780) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5973385289) (lf 3424599)) (node (node (lf 10403094675) (lf 927833890671411240) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 91270202916902) (lf 3825639465) (lf 3825639465)) (lf 1892547) (lf 107212585271320)) (node (node (lf 12550627475) (lf 13690994764) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 855787294299766820) (lf 117111478853765) (lf 117111478853765)) (lf 1941613) (lf 79171279880208))) (node (node (node (lf 10000375941) (lf 918817895323631640) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 122608298721342) (lf 128104447402149) (lf 128104447402149)) (lf 44535388905489) (lf 3440925)) (node (node (lf 95117487743109) (lf 756691607138664478) (lf 95117487743109) (lf 95117487743109)) (node (lf 167129056116752) (lf 1098981672567603212) (lf 167129056116752) (lf 167129056116752)) (lf 1007643) (lf 3260777)) (node (node (lf 117108257235077) (lf 109962706092076) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 127554087092272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315693605) (lf 13087260700)) (node (node (lf 8191075032088930599054) (lf 1032316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 801734195516145706) (lf 13490512007) (lf 13490512007)) (lf 7852679219) (lf 94567664025616))) (node (node (node (lf 7305658333200028598407) (lf 86867861291036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 1044909887320358920) (lf 11611234443) (lf 11611234443)) (lf 64327135043605) (lf 3162411)) (node (node (lf 113810124972175) (lf 102265185058846) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412517) (lf 846766899831537684) (lf 64324987412517) (lf 64324987412517)) (lf 8389402717) (lf 3375485)) (node (node (lf 10671546515) (lf 109963242962996) (lf 10671546515) (lf 10671546515)) (node (lf 103916399665325) (lf 936853186835775550) (lf 103916399665325) (lf 103916399665325)) (lf 7449927719) (lf 107214866743354)) (node (node (lf 1466531) (lf 1004410478438940684) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 9003074050948594499626) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443416757) (lf 79173293703184))) (node (node (node (lf 92918464454789) (lf 837768490630152220) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 828750301762093068) (lf 59926672416781) (lf 59926672416781)) (lf 103367511432038938879508502) (lf 3350935)) (node (node (lf 10035389090457605734408) (lf 94569274638376) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025317) (lf 7010564470111323176980) (lf 134702591025317) (lf 134702591025317)) (lf 12986944728738600517712) (lf 837759150552727568)) (node (node (lf 119307817394313) (lf 112162668904506) (lf 119307817394313) (lf 119307817394313)) (node (lf 1548449) (lf 103365099257892) (lf 1548449) (lf 1548449)) (lf 15638257865) (lf 13087244384)) (node (node (lf 8412490009117514285188) (lf 14966587440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 1062953972912341040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846250171) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6641584554839210524696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 1004393987374891044) (lf 11342766215) (lf 11342766215)) (node (lf 121510062301325) (lf 8707691962986127622194) (lf 121510062301325) (lf 121510062301325)) (lf 14093884496544902529118)) (node (node (lf 110511187435657) (lf 900822184887795740) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 6567779557548658819084) (lf 130303739125925) (lf 130303739125925)) (lf 1777815) (lf 3342661)) (node (node (lf 88520417976457) (lf 7600896320263237877800) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857885867424759972) (lf 9002839851673342902292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 843877) (lf 89619862372368)) (node (node (lf 7969822190145161576584) (lf 102263037886522) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 614467) (lf 6789203550022498926628) (lf 614467) (lf 614467)) (lf 7449976939) (lf 1335422))) (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 122607894986800) (lf 26940786647049) (lf 26940786647049)) (lf 8191291231262545068174) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 8456503324) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583339) (lf 882782497342357516) (lf 16040583339) (lf 16040583339)) (lf 14564368585) (lf 3375457)) (node (node (lf 1220629) (lf 92367299018792) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 882798996190953514) (lf 12416622761) (lf 12416622761)) (lf 1990851) (lf 107214463729692)) (node (node (lf 1279072873654468628) (lf 13825441870) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412634141899923931268) (lf 9002893903664964468772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307497500845) (lf 6862900443329807499280))) (node (node (node (lf 13221798021) (lf 10201333784) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 1099008066416705644) (lf 828755251310133384) (lf 828755251310133384)) (lf 114912724066449) (lf 3440927)) (node (node (lf 918813498284261508) (lf 7822194193255813709854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213598867) (lf 8560036925811680657422) (lf 133603213598867) (lf 133603213598867)) (lf 1810587) (lf 3244397)) (node (node (lf 954862087250813074) (lf 927836089694666796) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103916399648923) (lf 936846589766008882) (lf 103916399648923) (lf 103916399648923)) (lf 16443580645) (lf 10603749406)) (node (node (lf 88521357598865) (lf 1004392885984198664) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259970569) (lf 1062942977795948586) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 837748701971038224))) (node (node (node (lf 40134926082057) (lf 927833887449874460) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115115) (lf 6051198665889813790732) (lf 15772115115) (lf 15772115115)) (lf 9003002018649834406084) (lf 3211569)) (node (node (lf 10671480967) (lf 112160789856286) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 6567806583544469602324) (lf 64324987297813) (lf 64324987297813)) (lf 6241755165) (lf 3539325)) (node (node (lf 10330573011789929414664) (lf 954862085371232308) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341883) (lf 6789149506826970382372) (lf 8523341883) (lf 8523341883)) (lf 16040911047) (lf 13423108168)) (node (node (lf 88255274378863047984037892) (lf 122608164126734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 1098976173398310960) (lf 15772262603) (lf 15772262603)) (lf 2023655) (lf 810731499300290584)))) (node (node (node (node (lf 1335429) (lf 756688308737998872) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 122608164306980) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 855787295641944120) (lf 130306960629901) (lf 130306960629901)) (lf 3227907)) (node (node (lf 7379382255801213173892) (lf 102263037575196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 9002749775282748817420) (lf 103915460010125) (lf 103915460010125)) (lf 1826967) (lf 3391821)) (node (node (lf 720655664502898824) (lf 837761898123837480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228325427) (lf 90170691289124) (lf 4228325427) (lf 4228325427)) (lf 1892581) (lf 878300893584719896)) (node (node (lf 1946378259) (lf 113263120072776) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 9002812838871671652388) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 6346364587667236257808))) (node (node (node (lf 2483200005) (lf 837753100017549336) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 122608700391472) (lf 57727112224777) (lf 57727112224777)) (lf 1712209) (lf 3326229)) (node (node (lf 42333143965709) (lf 6862945487022662680606) (lf 42333143965709) (lf 42333143965709)) (node (lf 130853293572238) (lf 7674647252368028483596) (lf 130853293572238) (lf 130853293572238)) (lf 14564270233) (lf 3514795)) (node (node (lf 46731190509573) (lf 810742497369554988) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416622761) (lf 1098971778305130538) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 10939531292)) (node (node (lf 1302559) (lf 116556689047636) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 103365233475622) (lf 5302198343) (lf 5302198343)) (lf 130307833036972) (lf 7600815242275805528080))) (node (node (node (lf 2617368583) (lf 10201579544) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 87970057420808) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 114912656949392) (lf 3195173)) (node (node (lf 1171471) (lf 774706005782396958) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 828750302298963988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1728667) (lf 3277173)) (node (node (lf 2080579607) (lf 11543511084) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150620029098) (lf 936849888300892216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906676933) (lf 13087637548)) (node (node (lf 88521290481808) (lf 122608164077576) (lf 88521290481808) (lf 88521290481808)) (node (lf 128106595147913) (lf 7231952432688632627242) (lf 128106595147913) (lf 128106595147913)) (lf 13724936101522781798452) (lf 109960827043856))) (node (node (node (lf 79791760605869320014209028) (lf 92367432777756) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055131661) (lf 6789068428839538032652) (lf 26941055131661) (lf 26941055131661)) (lf 9003002017000365523092) (lf 3424567)) (node (node (lf 7600770206283894702214) (lf 954849990877544478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995749) (lf 8560054943508725055508) (lf 103915996995749) (lf 103915996995749)) (lf 1826911) (lf 3441023)) (node (node (lf 84122774184073) (lf 98964503003188) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 6789167521225479897124) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266164902) (lf 13826023502)) (node (node (lf 125905692598437) (lf 1004396185324437524) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162635) (lf 1062950674377408560) (lf 59928820162635) (lf 59928820162635)) (lf 2007225) (lf 83569326391320)))) (node (node (node (node (lf 1335431) (lf 774702705234247704) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 122606686961702) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 1098981675520393272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3318163)) (node (node (lf 2885804043) (lf 954875276826345500) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674276) (lf 6789167508031340363788) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9076798002143725928598) (lf 3424597)) (node (node (lf 936836693155217544) (lf 927833888658145320) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512781245633052694) (lf 1062939682751217700) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 1876131) (lf 10939990040)) (node (node (lf 10671579283) (lf 109959619510344) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 8560118002699601379364) (lf 117111747322053) (lf 117111747322053)) (lf 16040943787) (lf 774698303697944592))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 134154579509296) (lf 57728185999369) (lf 57728185999369)) (lf 44535523123217) (lf 3522841)) (node (node (lf 95117487743115) (lf 7822176178857304195102) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369121227708629008) (lf 8707691942095406694412) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 761883) (lf 3342691)) (node (node (lf 117108257235091) (lf 837764097147093036) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515673) (lf 104464342564912) (lf 1515673) (lf 1515673)) (lf 7047258149) (lf 10939760668)) (node (node (lf 10551960982613777367054) (lf 1015904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217785703672605851654) (lf 8560172046994641551398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438291535) (lf 7379472327789397770256))) (node (node (node (lf 11208351879) (lf 810734797835190300) (lf 11208351879) (lf 11208351879)) (node (lf 10994736873683535806474) (lf 8560036922513145774088) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1990867) (lf 3326245)) (node (node (lf 87420906365063) (lf 810734802667208734) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 738671705970737172) (lf 31339638579221) (lf 31339638579221)) (lf 9224371956932425629850) (lf 3449251)) (node (node (lf 10268893331) (lf 11543756844) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 114361827065936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449944167) (lf 13087703092)) (node (node (lf 1351843) (lf 1004392886252634124) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 8707718980185845383210) (lf 128106595131529) (lf 128106595131529)) (lf 16443662517) (lf 116557896908816))) (node (node (node (lf 110511187370119) (lf 94564442800156) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964941) (lf 738678309214519308) (lf 59926403964941) (lf 59926403964941)) (lf 729111) (lf 3359035)) (node (node (lf 44533509398543) (lf 10604216350) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573461) (lf 103364025516052) (lf 134702322573461) (lf 134702322573461)) (lf 778271) (lf 107212047613968)) (node (node (lf 119307280490633) (lf 900822186498523194) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564857) (lf 9002776810074652622884) (lf 1564857) (lf 1564857)) (lf 13282128667113555558440) (lf 1335392)) (node (node (lf 125906229502117) (lf 122606687879206) (lf 125906229502117) (lf 125906229502117)) (node (lf 59929625501773) (lf 127555966140464) (lf 59929625501773) (lf 59929625501773)) (lf 8389615675) (lf 6346391613663047041048)))) (node (node (node (node (lf 1335443) (lf 6862999526919656341528) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 116011094589482) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 1099008064067895404) (lf 43435743043599) (lf 43435743043599)) (lf 3293449)) (node (node (lf 13624254603) (lf 13825064988) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 9002776796880513089548) (lf 12819194023) (lf 12819194023)) (lf 5973385241) (lf 3359067)) (node (node (lf 12013707411) (lf 116559507521576) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 93469226172458) (lf 3825639449) (lf 3825639449)) (lf 1892515) (lf 107212585287704)) (node (node (lf 12550627467) (lf 112158508318796) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 1062952877159186468) (lf 125908377247941) (lf 125908377247941)) (lf 68726792429613) (lf 9663905808))) (node (node (node (lf 11074117765) (lf 113259898847256) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 127558315638888) (lf 128104447402121) (lf 128104447402121)) (lf 53331750395921) (lf 3490077)) (node (node (lf 112709673787525) (lf 756691607272882206) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 7674701295563557027852) (lf 1466419) (lf 1466419)) (lf 104576584825608356753915930) (lf 3309929)) (node (node (lf 117110136316053) (lf 112161729380396) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751532957843482) (lf 129753110380592) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7852564549) (lf 900827138461597726)) (node (node (lf 8191210140627843104918) (lf 122605076635662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 828755793683021866) (lf 13893165191) (lf 13893165191)) (lf 16443662515) (lf 774698309066784784))) (node (node (node (lf 1122313) (lf 10603446300) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 846777894142672904) (lf 15772000427) (lf 15772000427)) (lf 102762974726248130400632900) (lf 3195179)) (node (node (lf 13892722831) (lf 837756400431480862) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 7010501419716539875348) (lf 64324987412501) (lf 64324987412501)) (lf 6510321693) (lf 3391869)) (node (node (lf 10671546503) (lf 112162266251316) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 1062953976402378814) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 12483584058)) (node (node (lf 1351717) (lf 1044957718492545036) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 828760191729549360) (lf 1663051) (lf 1663051)) (lf 134705544077493) (lf 9664692240))) (node (node (node (lf 110510650499205) (lf 98962489376796) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 103364831576076) (lf 59926403915789) (lf 59926403915789)) (lf 1777875) (lf 3547567)) (node (node (lf 79724190736521) (lf 7527082322370501181480) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 8707664924895688933396) (lf 103915996881045) (lf 103915996881045)) (lf 12986944728738600517712) (lf 918841536031588368)) (node (node (lf 6789122479188201341064) (lf 927843784262795322) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515681) (lf 855774093315014692) (lf 1515681) (lf 1515681)) (lf 15638257833) (lf 10939777120)) (node (node (lf 8412526037914533249156) (lf 14966816928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323595) (lf 1062957271447273520) (lf 130306155323595) (lf 130306155323595)) (lf 138004951548090) (lf 711652310450946072))))) (node (node (node (node (node (lf 1106053) (lf 7379454317788934766616) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 1004396186398179364) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323533) (lf 9002839868166017318962) (lf 130306155323533) (lf 130306155323533)) (lf 14093884496544902398014)) (node (node (lf 110512261177481) (lf 102261024309276) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059277) (lf 6789140486433576091660) (lf 103915460059277) (lf 103915460059277)) (lf 2023635) (lf 3162439)) (node (node (lf 114908697043081) (lf 837761896110571560) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 1062952876085444628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 876645) (lf 107212048416784)) (node (node (lf 7969822190145161560200) (lf 12483264570) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1614019) (lf 846774597486788644) (lf 1614019) (lf 1614019)) (lf 7315742763) (lf 1597566))) (node (node (node (lf 4630585349) (lf 810731504266543128) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 12617146416) (lf 57727649128485) (lf 57727649128485)) (lf 8781650092566125297806) (lf 3522833)) (node (node (lf 1155085) (lf 1015836) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 1062926485121531916) (lf 12819161231) (lf 12819161231)) (lf 1777877) (lf 3408225)) (node (node (lf 29139004497941) (lf 92367433236520) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 936842191719497770) (lf 12416622745) (lf 12416622745)) (lf 1990819) (lf 102265520603164)) (node (node (lf 1279072873654468620) (lf 13825458254) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670170696942895236) (lf 9003074047650059616292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307833233612) (lf 711647912404434960))) (node (node (node (lf 7231862348606289805445) (lf 83571205996568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962468516) (lf 720652915320127496) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 114912791199944) (lf 3473695)) (node (node (lf 918828891648401546) (lf 774706003769131038) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 837768498751226002) (lf 738678309751390228) (lf 837768498751226002) (lf 837768498751226002)) (lf 2056415) (lf 3285391)) (node (node (lf 954862087049461892) (lf 954857685445673004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399583387) (lf 1062947379332612146) (lf 103916399583387) (lf 103916399583387)) (lf 15638241477) (lf 13087522846)) (node (node (lf 10805829785) (lf 1004393985495842824) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874249) (lf 1098971775351783466) (lf 57729796874249) (lf 57729796874249)) (lf 68727329415253) (lf 102264245534736))) (node (node (node (lf 79791760605864921497911300) (lf 92365419511836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 6272559594774731063308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8117540287063797563540) (lf 3244337)) (node (node (lf 113810124955783) (lf 113260301500446) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973740197) (lf 6789167512429386874900) (lf 101716973740197) (lf 101716973740197)) (lf 8389369885) (lf 3359103)) (node (node (lf 10330573028832560988180) (lf 954862085505450036) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 8560036937906308562980) (lf 69823216705567) (lf 69823216705567)) (lf 16040911015) (lf 13423370312)) (node (node (lf 88255274414891845003001860) (lf 1004417075643023374) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 103366441500720) (lf 13758980235) (lf 13758980235)) (lf 2023669) (lf 837753097467166744)))) (node (node (node (node (lf 1597573) (lf 6862963498122637312024) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 950367284521107492) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 936852088934760504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3252619)) (node (node (lf 7379454313395251101828) (lf 109957605818396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 8560036924712169029644) (lf 130304812884133) (lf 130304812884133)) (lf 2023623) (lf 3359055)) (node (node (lf 936828446616682632) (lf 918826689403387944) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825623079) (lf 801730904363253796) (lf 3825623079) (lf 3825623079)) (lf 1925349) (lf 878304192119652376)) (node (node (lf 1946378251) (lf 13422559304) (lf 1946378251) (lf 1946378251)) (node (lf 97926681079912863791333380) (lf 846777896021721124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726059) (lf 83572547584016))) (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 122609505796144) (lf 31339370061833) (lf 31339370061833)) (lf 53331750412365) (lf 3375385)) (node (node (lf 42334217707533) (lf 7379454321087469649950) (lf 42334217707533) (lf 42334217707533)) (node (lf 130854635782286) (lf 8707664920497642422284) (lf 130854635782286) (lf 130854635782286)) (lf 1777817) (lf 3539297)) (node (node (lf 46732801187861) (lf 7822257251347178405932) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 97867272699952) (lf 12416622745) (lf 12416622745)) (lf 7315726437) (lf 13087014940)) (node (node (lf 10551960965571011592206) (lf 14228095060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 1044926379994775590) (lf 6912811079) (lf 6912811079)) (lf 130307430383788) (lf 756683908678221840))) (node (node (node (lf 9597689991) (lf 83571340443672) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 936836692550746120) (lf 1400875) (lf 1400875)) (lf 696403) (lf 3227941)) (node (node (lf 43432789811215) (lf 6862999530218191224862) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 103364831641620) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056395) (lf 3309941)) (node (node (lf 204823) (lf 94566322274348) (lf 204823) (lf 204823)) (node (lf 9224227824150620029082) (lf 1062950677867495480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906676901) (lf 900827139937992756)) (node (node (lf 303139) (lf 1062972116733624328) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 8707691958588081111082) (lf 128107132035269) (lf 128107132035269)) (lf 13724904574675183108148) (lf 918813495263854608))) (node (node (node (lf 84122371432583) (lf 837764092583575580) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416811) (lf 846758103201513484) (lf 59926672416811) (lf 59926672416811)) (lf 729171) (lf 3506487)) (node (node (lf 1187857) (lf 10603986974) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 9002776801278559600660) (lf 134702859460787) (lf 134702859460787)) (lf 794719) (lf 3506559)) (node (node (lf 88520954929289) (lf 12080611380) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564831) (lf 846770199440212004) (lf 1564831) (lf 1564831)) (lf 1621353597059760200) (lf 14228676692)) (node (node (lf 99517145063557) (lf 116008409235476) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921869) (lf 1098979471933243440) (lf 44535388921869) (lf 44535388921869)) (lf 1908953) (lf 10200776728)))) (node (node (node (node (lf 1597575) (lf 94568200896536) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 1004403883113906214) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898083468) (lf 936853188714823742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3350935)) (node (node (lf 9597722763) (lf 112156629106716) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 846770197829599244) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1777753) (lf 3490133)) (node (node (lf 3422724115) (lf 113260972589096) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544167936022) (lf 1098968479770247204) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1925351) (lf 10201096216)) (node (node (lf 10671579275) (lf 113263388508236) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 8707691955289546227748) (lf 125907840344261) (lf 125907840344261)) (lf 15772246187) (lf 810727101253779472))) (node (node (node (lf 11074084997) (lf 900803496814116888) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 122608164470840) (lf 101716168335525) (lf 101716168335525)) (lf 53331750412305) (lf 3375389)) (node (node (lf 112709673787531) (lf 756691605259616286) (lf 112709673787531) (lf 112709673787531)) (node (lf 167129056116776) (lf 882808890453426188) (lf 167129056116776) (lf 167129056116776)) (lf 679963) (lf 3178857)) (node (node (lf 117110136283283) (lf 7600959372857044434988) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416524441) (lf 107762877497392) (lf 12416524441) (lf 12416524441)) (lf 7852630117) (lf 13087244316)) (node (node (lf 86441664369572064459407374) (lf 1032288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 8707908129171172032550) (lf 13893181639) (lf 13893181639)) (lf 16040943823) (lf 7600833256674315042832))) (node (node (node (lf 11208417415) (lf 837756396002066460) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 828737101985349640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1728659) (lf 3162407)) (node (node (lf 9731956871) (lf 810734802801426462) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 6567779561946705330196) (lf 64325255864371) (lf 64325255864371)) (lf 6510321749) (lf 3187075)) (node (node (lf 10671562903) (lf 102266661453876) (lf 10671562903) (lf 10671562903)) (node (lf 12685107381) (lf 129754989854828) (lf 12685107381) (lf 12685107381)) (lf 7047274535) (lf 107214464335924)) (node (node (lf 1368227) (lf 1004396184787566604) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 8707746001783609655338) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443547861) (lf 9664462864))) (node (node (node (lf 110512261111943) (lf 11543085084) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055082509) (lf 765699906978791436) (lf 26941055082509) (lf 26941055082509)) (lf 581655) (lf 3391803)) (node (node (lf 26939175837705) (lf 10604232734) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447589) (lf 1098959680723877908) (lf 103916265447589) (lf 103916265447589)) (lf 1827023) (lf 878288798419763216)) (node (node (lf 119309428007061) (lf 109963645616186) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564833) (lf 801730896981262372) (lf 1564833) (lf 1564833)) (lf 1621353597059530792) (lf 1597536)) (node (node (lf 6641602578041397330052) (lf 116009886548010) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 129754989428784) (lf 59928551661581) (lf 59928551661581)) (lf 8523833403) (lf 6641539518842936737816)))) (node (node (node (node (lf 1597587) (lf 7379508360984463310872) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 122608164356138) (lf 57728185999399) (lf 57728185999399)) (lf 61028197556239) (lf 3326217)) (node (node (lf 10403045515) (lf 14227767324) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 801717702841729036) (lf 11476983951) (lf 11476983951)) (lf 6510288969) (lf 3391835)) (node (node (lf 12013723795) (lf 954855488301465640) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 801734202898137130) (lf 3825541145) (lf 3825541145)) (lf 1990891) (lf 89620801110044)) (node (node (lf 837756402512576650) (lf 13691240524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 1098981674178215972) (lf 117111747289221) (lf 117111747289221)) (lf 68726792233005) (lf 79173293146128))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 129757338894444) (lf 101716168319113) (lf 101716168319113)) (lf 53331750363153) (lf 3522845)) (node (node (lf 112711552868493) (lf 6641602572536254922782) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 8707800028486463782924) (lf 3959857203) (lf 3959857203)) (lf 1827037) (lf 3342697)) (node (node (lf 117110136283269) (lf 927836087681400876) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104749883086422042) (lf 134151156957232) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7852564517) (lf 107212987695134)) (node (node (lf 8191210140627843104910) (lf 1004379691844468744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 103365501911082) (lf 1646665) (lf 1646665)) (lf 16577880243) (lf 774698309201002512))) (node (node (node (lf 22541666230281) (lf 86869740339228) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431499) (lf 8560117987306438590472) (lf 102815948431499) (lf 102815948431499)) (lf 102762089264516544363790356) (lf 3244331)) (node (node (lf 10671480971) (lf 837756400565698590) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 7231862348601457147924) (lf 31339638464533) (lf 31339638464533)) (lf 8389369941) (lf 3416479)) (node (node (lf 711652314142883974) (lf 918833288486420532) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916332548268) (lf 1062963872007028816) (lf 103916332548268) (lf 103916332548268)) (lf 16577798375) (lf 13087752250)) (node (node (lf 29140078370853) (lf 1099000914021089292) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 103366038798384) (lf 5302231115) (lf 5302231115)) (lf 1103514964915290292) (lf 9664708624))) (node (node (node (lf 92919001325701) (lf 12080021532) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068262641749675245580) (lf 1062937482385784844) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1827033) (lf 3195205)) (node (node (lf 88520417992845) (lf 7822230227550390878248) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702859460773) (lf 9002812830075578630164) (lf 134702859460773) (lf 134702859460773)) (lf 1585320401457348696) (lf 107212048171024)) (node (node (lf 7969714099905612644488) (lf 116560715481146) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466222612640) (lf 1044925280483147812) (lf 104466222612640) (lf 104466222612640)) (lf 15638241449) (lf 13087260768)) (node (node (lf 8412526040113556504708) (lf 122609506451536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871693) (lf 1098992666072973360) (lf 130305886871693) (lf 130305886871693)) (lf 14020088513050675347548) (lf 86871619387416))))))
set_option maxRecDepth 524288 in
private def p19650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108a214c4f7085110ae27b842a859b076c16642cf83b60b3a165c1db05950b1e0ed82c68593076c16441c189f207020ddc4f9037506f627c81bc837f13e40df40cb83b2032a616c4f9185934960aa817e838713e40e14d2387721252690c14f09f712842778169196e13ea30cc4a1185218643574d1f888a0f5a68ec2e305ca2e3a68dc6770c8533ae0c08185026a337a64ac4f919290f361e68494946b116c51a4c838b96320a320c6410dd233aa67cc4ef063e33e2652c4e7194931e62e58c789a33062c6594c83889e139c64146978d2e1b8a68bc18b0349321e2f984e70c0131d62778c74990718040978c8281ab13bc64340d181a203540104c7989ce31e227fc4ef09fd345627a814d0361344e27081291949330e0ea8cc29a23049465646898daa1a2233ec6af194a18fe33e863e9a1f062c61346e78dd213cc37386069a1b13bc6438d0b8d4a1ba43738d058bee13cc1b28d049a1313742fb8d0783220d9c63dcc7b08ea11cc2cb4d058bc2181a649c5f706ca324a1fdc0a707f5117e05e802081f7113c22f406380c603ea67ac4e119e931e60978c788c27001435186129a0713740c58cbf89ea32fa613c4f506d2309a680c44f024a118231cc6a70dbe18e40d34cff824a029c0d146978d5a1a5a313c67d0c4d1a3e374868e99fb00cc0614cfb897612cc0d2446588a211922b5c4510ad533e60a78cb899ab127466a4cf782ae13e40e281bb030a06040688cf694a32ebc11a8a5099ef04cc66f4cf582520692234c45108d133ce651816699e30d9c2cbc4f30b2d33be09f8137004133b60c88cc6999f13bc26d85f3199d33ae31b81a699d318f435686e28b2f165c0d84ce789520602672c4c3098a0d3a671c125034933860428c3e99bf01e4037802099bb17d46404cdb83260c4c19d866b8cd619de36f86768cd31ba43344cd9875a1a66374869908f5335e25d8c888d231b243484c25984a12e40d34cd58252059a659c4f506d232ca669c0ad14fd3346193817c999f181c64884fe88d304f42344ccd88aa1352665c43f00c2293a664c5f31911331e09381a4998b01840b24cc38a9207e2659c5f31966309a660c49f087e13f2643c4dd190d32fe643814d0d5e06c4325c67d0c9532f65a48b5905c22c4a65dc3130cdb1b543364cb989ba12846438167196f1aa4319c6d50c6532d62f285e30a5532ce1a68c88985713e41b88c2a992f325c3204cb18076050400c80c8995f11442748468995b11442344465872a1192655c5430b5132a622884648d571ab43554ca7823a0b1a652c1910349328e638863098db062c0a68c6d036118be31781668bab17542ec852a994304a463cc44f18f1327e2fa8600993b13bc61486a50dd219046134c9b895e060264cc31d062531ee2798c7a992f1ba43524c7b89fe1a9437486410dce31ea64ac19701a206ea649c2bf068d1a4e24e844f0d2519c633e867099231a94647c6e90dcd32362f98c290d4a1ba43738c88991717b41bf4c8989e617841b48606990f128427f4c85832617d427a8151057e0d8c19d86770dbe190c0d846dd8dbe1b72641c6e10d2a1182640c6970d5a1b8c3004c77895e0cd463b46958daa1a5263fc44f093211842bc8c2898fb1b7436f86ea8d2711840b386930dbe18c263dc1b108f2181a63cc4610d2a1b5431d81a498ef071c0ab818098eb180427f8c3998721b72324c6ad0c9131ce61d81a498e31b7c31c4c6f8be61802636c1a518d71904374863683cb00c40f2456b89d20e5423345698ad615a424a405983ae15ac02c4c6980760322633c09b0185032e2c7809b0516099a063c0c70012032a632c1db023a0bd43624c63895616042f84c6183b60bac2de82ca8d071a8c3414c2187fe103426a43bb87760082530c38108b60e42368c1db1841016602c820a8c2f185c3684a4f949e298262fc19d0336008262ec36b0695293e1bd8a4e98b703cc15a4c598a9e16a2365c6cb0db21ae229ec3810a7a116c1c9463583aa010417e81fe8c3305a430c86348c2b185436743a9870e0ea262ac55d0b051b0e62a86c28d9b16ec308c6810c221b342e74c5783aa00f414681f698ab1b6433246578dae195a629c1d5008a154c0fe46b58a16185c35a4c518b4e16362c5858d09a9313e32b86d70cc531360ea85bd0aa207fc00582ca8cbb1b6432e46218cb61882625c387008a154c1d2462b870e01142a983a68c2b1854315465b8dae196a20bc4850be1104e20b84c10825188e35186228d8b16f416646c183aa01142a981fa8d631b14327c6d30c9d183e30786b10a1516be32d86d70d8116b62d6850f0b5d31260e9804d0405311e374864087a711ec32286d50d350f2e1e983cb092916462c885b8988b17ec2fc852a988730b40e18593832e00822c8c5930b221352620c4ad030530fe25681848af31a9c2bbc6df0d2514162bc85050aed30f626e81a309fa30ee31c8c398dbe1a9a61bc3df07f130d61f4842a986704f40c14c3189ee0edc1f18441084930be12c82ae94a3294452b821f14b518be32086e90c5d165e303834d8c921ab4377434783220cea0c3c59709a905f60c3848502f9028e1a380a304cd0d2e1a684d3069530b60ad8195038530ae0cc81bc985313bc24c84d709fd309e0a881b0984b136421e83f889f7128427d4c238132027426a4c21823a0b2a60fc1cf03c9) (ReplayFast.packedGroup 6 0x333a6f8c19502b606f2346c5cb0d1932e626b8cb88cab19541c74def82b630aa6f6c14d0d4537ae12c829899e7049c26e8cf319d937a601980c49bcf09641a54de583360b2a6f1c5c1059531fe0ae8c7e9bc303640df462f825212740c5862e9927324c33b86eb1a09377e1b780d9038133661b781c089e313c466c4ddd86b236e26edc18b1a29376605684e5034d375e07581be8d2704ac3494c81990211826eacaa904e22f1a66ec49d09be172c66e8d469ba7167c3014dcd9b9a37546e98bbe9bab09ac13b8a969ba709c45514dcd96f637345b74dd184d609e45e94dcf84e62fda6e6c26d1511372e13582771539372608c815e9b8f01046e2c55103fd18be0a6862f1a290ea602183a889f7018427d4c43875a310a2b0c5610abe12526ddcdbb16b1370e33c84fc9b83153c14881fe9b7f0da44b34dbd996e13fa34bc69718dd1a4e26f86929b772d0c16d8b129b730dac6dbc25906a132ee12c829284c3098429546718ce21bc2335c5e119761bb2189c14f057e0d942f08c930cd60c4a32ec65d0cc936d60c884e7034d36ce26e8d169027204c4a446418c82343a351c1270d4516be2c385370b4216bc0e94db186d2340a0b3c12702cd1b9e2f983670dd231f430346798dce1a920a4c63d0cf105160a4800b02891a6e21e80ad0d3536be09486a29b3f03ac618406580ca0592349c14f0b961a4a6a9c14f0d4524ee2708d9f1851204e4098877102e0df44aa84f302521384227894d185233e40a785e10d4a1a9c35488fb0d461a642bb863308c203ec0b285c50782354c49d4dad9966252a6d5c6e90dba190a6c8cd910c6d36a618e86a29b4f028401043e18c1e0f826d2c3e301d610aa6d1c5f3190531662c78c589b4330ec06a4d9f8d4e31c468b4693863a1a4a369c43d0da5059e18e81669b3b30a46cdcd390d4936662f08369199d365e26b84fc9b2b325c6144609869a18226c9c5cb193d36466238d5499af30a41b181930d4a311c696466f8cde19b432486ed19ad363e0c983670bee31ea6c6c03d03fd362e10282449b1309941a84d87819e06ba6a9c05d02c6354c24749478d5218cc3528669029e059c0b4812500ba0c1c12582bd04020c52409cd87102612844a34d87893a126440a46d380be1b4a32ac6850ca903860cb80e1037536160c581b099e305446784d838b9604bc5844d8182a233246bfc5e108f61bb26bec151035d35ee2a3824c9af3025c0614d77876e108a6bac083049935ce35585009ae301cc0ac8d5c9adf124c0c04cb9997211826b6c1c31ad7037c07280209ad3325c27e4d67866e3596041817c9ac7020c0c24d618bc231b26afc57f0a55357625783370305356e2a983a89ab3124c0c24d5782ae06126aac363032634b26a9c38d01f5117622e8c409aa3014c12343f9815a0fe26a7c03f074935362e086d09a971a5c2ff4d498d9a093222ec4ab0922124c1ec845d0be1351e26f812b0b9611826a2c4cf08290e6625285d7073232a26a1c0130281350634886469a7f17cc6754d018b8a340225cc5f30c090fe62728c710d16068c25c83f89a7b00ec0614d3b84c60d4269ccc47191e335e66b8c269a6f06640e14d35806a0232699c019028133ae1b48ceb19110f2623b83c89a6300440464d118b8a3442697c14f063a05a222ec5c508b910461f384109a57152c2d4445d871a1172690c3e509a933ae37786490369331e0a6818b035d330626e84ff03161a9462381ae9923324427f4cb98aee1a9c27f4ca18d4e13f263fc15b004131b62f98606891f12ac2c0848f07b1310e23d86ed0c151b863708600987b12e4210457989fa15e4230461388da312c185450b8c26142a374c4e7193d16562ca82668dbf01142a981fe8db3311c35282028daf1374695448f891e17c236ac125195d1b4e18f8d208d9b00d401c84668d930e7465446c7808211aa35fc5c50b3617fa359c4a70bd60f5465446ad895233aa351c4ef197113d627a8c6c8d431384650469f85ae1b3234ec4f918851a6e2778c3c8d1b135c63f450389ce331a12ac4ef198107962a081e4836713d40d9420389de140a0e8c1d10405074e0e9825484af074c12b438f87020e3a1c8c38107210e4e1c0839283c7073c0f1442189e21082230c44f08c11176227845c8a0313bc280460789e6181a0dbc4f5036d06be27a81ae836b13d40da460589e61812305c4f30c15079e0e781e683c3073c0f0463d8d5a18f2002c6d3000919fe36c867e8c9b1b6432646258d92189223dc6d508f5183636f860c8d171b7c34646618dbe1982343c6e90d0d19d637486748cf719ec35f46858cf61a1230ec6a30c3919ce36386728c531b1c31443b58dae0ed2285c6b30a1512f635084bc8d0f1a7425e460d8d3e12f223dc69b08f50f8634583e0876b1a1c1da40058c1a0012678c5f7032633c2696c151036313d40d84d2b894213f627784fc9a530bac2de811f0595119625284e908c9349e0ab81bc8c1313cc3044ca783b6329a29ec02f0a791b160ed86c4989b0bcc6264c3589ee30d20ffc1d503fd07f60ea81fc87430e1c1d043a7870e0e9a2e1c4550b85028e0ec80a28247115c09141f983aa07e20fdc1d503f507de0ea81f68417075c105446d88a211b2233c45108cd11ae228846a87470e1c1d143a5870e0e92212c4f70849099e0ec8266884f13dc213442389ee)) (q (ReplayFast.packedGroup 6 0x27340e98a18856f0c7c31742098a36082401042918ac6082a145c20b0559084e06789e083cb07945128a09042228520f2c1e5140a088c50b41e5842e083c50541d38ac6014e029820a81ef161c0e940f581ea28544e48213141103d607a820f0432271207ac9c7044a2812048c04900cd0136050809080570d343054003809a0d7400180a700560a4c0f484c7099236e407b8a3a809b0d741bb89fc805700ac1ae800304d228ec151829d054a0ddc4fd89e113ea280c079804d01e9043e2f08cf081db12fc23f82f105e632b2015c02b09f2043c0768363021f0d7426384c91b7200ac1a940f789f20d4c1b180ed86ca22f2015c36104b60d740f4832506fe02440158a0c812313dc27c829f048a0404076402b85a209a40018a390c9a199432986230ca219cc015835d064a0dfc0f480a70536096c26384c91b72042415080f7049a043c62d8a2514660ae404884f709f2078c05983eb039a021c0858a2f1c46106c4d041e389f203bc0e6410f856e278a07bc2d11472193433286530c3a188c015823d03c6043c4f189c101ee0ad2087c4f9021e07320f1c23d091a11fc0c181330272078c2f58304821f024405384f701de043c15a80b313920fac0248067077e111a084c24702120ac20f1c1db040a385c292802083c30cac6b141cf89ba127c70440958be631ea016c4e70bea341a001c35d0005009627b84f9012e0092001c2d1012a28a44ec800304d20ada012c0fd01d9000e0e782690cce198c327865b03ca07840f18003004a00b429685070a6a14fc29d82910516074c51089ed1446102c23183a885230a44521428383c2078c29f89df0a6a27742a089db004a00b44df828313a10d4e27c88ad06d22432148c9cf13e22914520828388c60f520e8c04d03a104262ae84f70b1216e204ac09506ba283207cc5a30a55025604a82810506276207ac55b189d02561ae89d9051a28a44e981e9012a03d407c829106a613dc0a88369036a191c62386910d4a0fb4084891687db02fc3c9818b19661ec2084c1090f561eb426c83df09fa11c42104109821203fc4f3842f12210a4627b891b0f66042405f80ff0522244a1a9c4f709f222cc3d08109017e03fc4588291885e279a07cc0f5012a0a444e981e909da13e449388b70f5e042405f80ff121e219c4f489bd13ce0fb41fa818b06d234b4321860d0be6249207ac09503d203d41a9819301f20d9c0d986258c961bc468240f9924e13dc48d84370326123423f83631aaa191c62386250d4a03e402e8475124219e4250880d065e30ca33cc92709ee38ac48d44758932365a1a9c28d03d213dc26484c7097e11fc23a89271236243421b835306a20bc41798361195a054433d892088eb07a423a81511a7e249223ac28d03d20da42f084f708ea241421b890b09b617cc33c850088eb13dc26484c7097e11fc1a982f105e632b423a8919123e10dc0a8867b8932365c64b81b488eb17cc667847519d503d614681e90992131c27c84bf08fe22f445b80f5115a0d4c1a882f105e60d846568e3081eb13e40f488b709ee22cc21b8914812b19ec14681e90992131c27c809501ea36e47198865122b214427c88b70322137431cc6390a01219627b80cf1236245468488649c6713dc27c88ad019e2412718c8b51176178424c8cce812b0a341488094857305841914095812a09a415c8587147d19ee1468a1e8cb315cc33d865881db013c07647ad89ee1ebc3d6842f0f55274e4e9828d13f928e601581e09423284451c8a25044e282a337c15106d219bc18b4e2f85be2e7a508ca11146208ac5044a11844608c4508422d844e08b452b4dc986de37840de808a983f05b46e446b18a76307c35885a0983f00ac60f465d87a2312a15cc2b90cba074a627c2b9189e0742716c31d062537861b78de09c57033c21b86d9036537860e48de09c53072c1bf4e278b7a0b2a711ce23131610cc4cb4e2585be0b545bb4c05980a0b7c16a8b8a980b2e5c16c8c049c4710bc21c898c8a8f16242d343d587aa151c01c83a6813f046c04f80209c43127c1014e1f95462dec13e8bf69c3b00e42a383d50749386e141803d019138661858e17823a0b3a70ac0090032050a60cc01b001e03225cdcbf1173609e460c4579893215e20dec1c70379384e2a881f89a2f308c69e46318c6231c40d04ca198e23282679cc7309fd2e9e5468ba704f62e0a603c08908952eee03f807300412e3626e8d911a2d2e160a784a119e52bfe611803f01852be6654814695af2be457f8b8d05c62b5a57fc2e105be2bfa57ccc0715f20b945c24b6b96d62a141358a9e96d709c41368b7695272a4c5dd827716d506ae01d81468343068425a81aa9c231e3c21e88389c1f010c0104c258d4e1a2c63884dd1849383604d80c49c17010402284669c13366c27f4e0784b20d2c6ff8e029c0332a47008cac9c0b06640e64e03995a32a408e8e01808605026ffc4c3098a0d426a6c259052918261b486091a1d10a62148427092213440e1456b894a15aa01fc03b007e119a068cdf101a1164e1a88d4d0695034606881bf9be207040df815d0b25035e06980d70041370601e8dc089f710fc27d4dfd894213fa6efc1c91bbd36560a8818b06d236540d84dfb8bee370a6fcc36d03320d3a6fbc199037d37d6242849107b12dc613c8b7091db34144764df38bc2) (ReplayFast.packedGroup 6 0x143c0ff47b58712114c24a40bb816a02ec01047b3895204d469241238582048a3d8caa908b629a23d7c7af04f609b45eb47af97fa09d45e1412382aa048a3d6c4831add1eae104820a80b7056402d433b97e62fe422d8af480db1bac33b833a80d704f43d5400180d6000403647ab86563592167c30b060616f416747a386e237da28ec51d03ae076429185b905551ac613e86b08f4313747044167829e059a3cac15119d5078619281e08413075c104422d845608b22bcc4d70af11e4e1718e2e876b09ac6e7438387060ed20dec157037901460288c1e8f1b026c70d474d893a351a350c1570d411bf61808dc68db304bc49d46a1838e30aa348cc790976320a33dc1c502ae061464a8cde8cf30dac1bf466f8ca21e0a333c0830b0519962e58c808ca31dac2cf874c8c9f02c437e44bf888a12fa2fec5fd09a9193656b8b0505a62b82323c387071212b41ec45879bea30fa23cc3670c0e11e40d845458a0e2f3c13c8bbc8a0f09ac1398bec897f0e1c1c48085095a0f5a1facaa1156a09bc54a43d58322013215ac4a708cd08a60ab8213866a326a0f1c6d7187633b20f0c1e90499074e26f8d4b08c104261ad825903ea0a4a076c57d1abd013624e86a0804b03b4084837f03a6072c026802500061324263848d08fe07840f1834f05e60bc40c1823d07e9078e49a8931125e365443741e1821e064c27b8951128a252c3df8363056903b608481d3004a04f407685db060d074e084837f009a009400184c9098e204c076834f03a624d440789311b6221ba0e9c10f1036254443c83631a0504260128003097e11fc19382f905f632b440989fc809b009400184f9097e11fc4638109009a0dfc192832705f20bec47d87f5195a33e409488c4809b000c27c8109009a1e8c01281cb0fea204c07684f9098e13241a788c1118e34344664109800613e4429404d800613e427b88c3118e10dc077804d039a03d6194837e809b000c27c88c709ba14043528c8f00060c9c27c88cd004a1324263848b091a11fc68288c1069e0bcc1788183047a17c2012c00309ee13e408481e103c6233446388c310a6137421b85010d4a323c682810903a6084c1bf800309f2078c0f0802501ea23ec26484c711820d4402689e513b203cc51441e383c203bc00181090452062c0f1864d07aa137428086a5188e141c0678d7c8a0f08a41ea84dd000604240f080ef03c6193428086a5188e13dc687894487ab08a40c5800302122544659894e83c7074c109837f03c6000c07a8109050623ea1a9c6a5188e35f215ac4991c5508a60e9821306fe078c00180f5021223ec1148871050702242c0824c8453078427b8109000621cc43a843710f2366c710421383c203bc00180f5021223ec0e9848d08fe0ddc2838185011219342a289fe83c7078c0f0ca29004a042407a82d1056a199c3278a0d14720a0a012c00301ea042447d81d3091a13e423f822906c20f541a981e10302061409e802504261efc32387b884270d8427b84f90ca2084c4a288c31286161c43942138ca213e410988cd1196231424c841a8ca313dc27c88c7042624fa326c4f70c9a194449f84351271194621b843f126d193627b87b90f6e10cc3da46478f2a1e8c3de858789ba062c04a454589ee123423f81e1180e0612283c50706c2000c27b85450b0e205449f87b9129e05340678d3e8b0f161c408878d103210dc26d862f9b3614022c3c361029a12843178587096a136c71587bc8b0f13fc3528c470b0e06d2317c4a11b32250a2a2c4f710361efc4a88945029a128406784370db206d229dc4b3097632fa283c00309f223343fa88c70942232c20dc3611be50f56084800309f22324001810904520d8440b88771a0625321a9c3770453000c07a810911f6074c1bf83d50452093412281d7040a0d4c0e58813007612fc23f85eb0afe160465483a5070e02dc6774353800603d408488fb03a60dfc1ea8229048a00ec126856309ee132426380c31af2026c1a882af0b72147c2f5835287ab074c1bf800301ea042447d830b07aa04142f5824c87ab074c18583030b7a0dfc00184c9098e123427c847f039a060c01980c30032026c1a882ce86a7385c182422982e60f52084c0030a0e08a42c78109044b144c2d441098452106c04d850706a6074c112837f009a042415082050196131c264834f05860b042c781d90c5e15121a9c41b0a0e08a41128a3b01ea13e445c8369125508a6514853b143d08961b580ca83a70df44fe40f583a607941a980f483a7074c114837d13e608944fd41d383a60d4e1be83528c5f000c26484c700660094157809b0042099c160834e83a7074c50846238402156a2a2c24d048a158c102852b0042151401d830a80e301c46c545879282033c3dd455d85e20d3a0f0c48d08fe07822adc5e10cdd089611289c286a70d4c4fd453f83b2099c29080208a7709ac5064507947e28a413c8a0c89db27cc4fd826b13f1118e2a4803d03f5106e4ec8a0d04ee28a2121c1931a2908f62a4824304790fd6245847f0be108f601b81fa83a708f40e943ed8992131c6db43d589f204140e640038652000a1d4c56704150d4e10689f3041e089c4fa81d314010ae62a382ae84530ae41a98a09045227221a9c22f0446271215cca25141608944e5400386ba000c1068a29146e08c41178217147a))) (q (q (ReplayFast.packedGroup 6 0x24e20ddc4d3037533a66748c8699b318dc6388c8f0d4e181c23984fe832b12bc0ca40638566018a234c5db08d119ee19a84af0cf5334e01b817c93b7166c4ed45618ac2160a3d1c0d90f45270e0c989c299a31a9c2bb874c87b712ac1ed491b8aa2246a57ec53315f933362748395081d320651086d10b82135260ac089187d04ce0aa81331901302e25080d50d5218cc0b340f181e2059204cc09901892e761698c0a96df076c0ec83548abf157c5864b6984ea2da24e5c50d1395157e58e827114f10f2e0eb81d905590e9e2af85610796129c1d343b596de37441da8bbe96df2dec5ce826f16dd300e60a8b00970f300c16b82e1170d300e5c782db1805305668e8c148a63008c29883c508b60e4450b85748c4b167c4a445638a1a158c2ef85f084870d9c3128242983f307c0e04cbf86f62b32657c5f706ca01b615f806d1a090d1e2fa83469943171464343098dd2049415e85c50611326e19681e901da091a64bcd210a550a5e14c82fd052d325619b8c6299030cbc64d407582b201d461f4c7b8942059a4f9c36b04cd185e5678b5905c62d22308c45b0c22298230ac6170b9d015e02c820b00ae125229ac36b0b31118e06180990375104629a81e687af0dbc6eb43bb810a12b427483950ad611144f983d7026a0eec05b8410851b0a3423145d1822e116c2dd81310c2a1742314c1310c520e4a17ac2f50da1046e08d819e960b0dac582489589ae136426e889486a7062c1a9850098f307540eb83310489316e2dc82ae989f1394273899c988310b406b8112987b31c43538500986f072c0428cd0986730ec6524c2b8dc61aac23a4c1f895e0cd40c28181009e00d404f494583aa25140fe4c099aca020c31a8244980f115c228814697fb055c0e38cd8859316f41644bf982ae377a5f9c19302a20d8c0db4bc389c602b46508db492370c0448d4a41978629022aec2fd0ab911a62548468808f12940234b9f98122e7c1698c148adb10dc2b64bd7856a177a17dc2fb10dd2e565bc8b9504362d9256ccad905ba2e625e1cbc31c3e09dc55c4bc384fa09e45514a41973a290470f4b0586b20dfa57fc4d9087a140222ac11b02810b3622884550bbd0a06005800906860a04133851f05992bf61e2838e832b0cbc67b81950cf52b860638cd288bb04a427a417182e205bc0b5845c9553136c28041b5886e06ce0da86a503651b262eb84a70d91287e2288afe931b13cc6c0456d887e2632258c4db0ada25021ecc05d0b020f6223cc2f30b7a177a238c193191e311c2fb84788843054450f41b3819e10dc5228203096a12c423881b31a821082534c43f1c41291621b8501036a1a922bcc12b0af1232e14c88cb0525290e046824a948309ec544466589b612643324a3f8a9228f602081fe9477081c1254a398b1e16a251bc54b0bbd0e766e2839d03fd28a62cd8dea944b17e42fd80ed188a17942f84a238be6180a510c45708aa0b2a3dec2630149165e076824c864b0c943de416980be05a229dc4a1029a0da42f08e090a7612d42cb4a1f8bc2165a347c4a7195d11de6b986ee82d30c7c0b441b58d1e311c06781b5036611dc61e4a198656286220ac41508260f8c22547cd89b631ba340c1db0f9918a6314868080b7081402d4a19811231021cfc39f08cd206e071881a942f19fc35c4a1587c611046bb4a0d80c2264a505c52b188a33324dfc32b137d0d361a681b6862f0af418b448389063562502cc5f1a760082501c12908c128060948db293ff003400e814093fb09f459e49fb8aa60e9a4fcc04103ed048e099812293eb096415449f3895a04ec02349f18316069a4f6c1f3052527a60ed81d90695279e15589e5855e015410549e38a9a152c65449e18076050a4efc1e904b20d6c14a49dd89ce167c4de89db99d2180a4ecc0bb0525274e2e2846a939f0d8c4e149cd9b4236d24e5c5170b51028e2c780a29393098c15749c781ae04324e2c59b07ea09d413d8bbc925f137c497407b80f604324e1c4db197d270668d833c8247066c09149bf80fe04e40be49bd89ca02c40d3494f80de02ec08849458a26008249dc35b12750e761ce846c928702ac0d3459986b6379a023c39b0d9a00fc705804684cb0f9413285989283136c27f493f99d2069a49dc2591bfd245e1958916926b138c6e943fb852a0a4c2cd83fa874b312c49a83a4927310c461b493783ea0a521ddc389077524d62a68294853722cc14d492f82561992407c4e3101d247e01e886e918b2e3c60182d9160117f62b4820a87a3143446243cf8a4a14841c585fc87470f441e7824d074301146ad403987460e8462580391af512f623d84bc923701040fe4919808221e248bc1e90615245670c8304922704741664077901a01dc126490f83aa0764149490d86c60da44c2490b83d20a4a482c2bd067d23360f4829a9197153c0fe48c58a2e169a210c0cf0841022e027808a91870b4c57e447f88fe1352459c5110a3e169a43cc54f03fd21d612c859290e7097c1a848718b360a62437c55103f921962e282bd060d214e12c82aa903703a401048198aa63632408c59b05352036406824c8adb30e464f43b9877215b2407c5f51ba520366a8808c884f0c941bf43b7884e10ac1db844c8c2732b42528612887310e46e147cd83aa0c0a3dfc4390f991ef60f8830a8f730d9c6fd47b784ce) (ReplayFast.packedGroup 6 0x5c00f815f0f6902365d88227175501a60928c36809312840a78168808b138422e402f857e336a011c533078602441c7400180d2008c1378b0d005e008c1378b3704820124011827504de09a42a980450d8218d40ff8d5105a20bb453c8b31167e2b2c59785370b76000459c808d167608ec08b408d841a02345268239022f0c3c58d408d878e058c28286bb0ce60c8a000c04504d2154c0ff82d10d8208342008c4b1ab619746b783bf08b2293407785cf02c6000430e86ce809300bc011827504de01a41348b33161a0bdc59b881914f100be011827504de01a41348241005e012458682f714f2195c59d4049804609bc0348b0d005e008c1378b3b00920904011827504de166c6a382690a9218d40138539007a36346a882d105da2cc45658b3f165e058c22d81170ba2167c3144049805e008c1378049149a09a411e8b3a809301a4011826f161900be120838d004609d4137806904d201241df83c5078602340178b0d05ee05d462b81f7006e291a0bac23f1499023658680410dfa0bf453c8a4d1672041c06380c3080a004400c808d028e05d46544131895232a2017c02304de2b2c011826f00d22c3402483c3078a090429c802304ea09bc2cd802f1afa2cfc53c8a4d1672315c083820d0472356458d83eb0aae14f434186bd0ae100be120802304de0bfc59f802304de2cc412082ed08b600bc02483c3078a14e4011827504de166c53c8a4d16722cbc083869f1ab20fac1c940498482008c13a826f00d209a40248b0d14f200f462b8d5105a20bf459f81d11595024634181308093008c0348049004e083429c827504de2c345268239051a2c6c2ab865918910126120802304ea09bc0348269012214242ab8b0d14f22c6c01e8237047235445988a4d167e012416882e305ae36345658b2f0a221b42048c20d048214e4011827504de01a41348091161a29e4146803d149a354459f85310aea2b2c35c82fd0739024610683910a72008c62484090d721af433f861d071e0fac106802304de01a45868b1b1ade08e407780911499102610685390ae90e4629c8658851b09a45868a79158600dc6cb4241804609bc59941d1805e14e40e886110d061424098c6bd0add012629c8027046a285c1c7859f0b9a1b2c2824023964601245908023164a14e409880691616166c13482f71afa0a3411f82411496352c594852f1a8e10242b9428d965a0bdc0fb8c5703f2001c0058041006e29dc28685110a922b2452583f71652116c14683910442082c58c439191fa119447f404980462c9429c8131077e01a4585859b04d20c641c88615165a2c8c02481f703f2010401b85491592292c2c38b2905c608d40b188048c2b09a46be8551009207ec01e8d7687230e4459144098d722b2401e839c872301a45858023164a14e409883bf009208342cd82691a96351c01e8d51165a36342a48b290a0a1ae433f81d115920e44525808701123564232814483a300bc530404983a20bf40178ac8804701a458582690aa6011436081ff00922c840118a4b0472102458c40238092008c590404980d22c2c02282690aa607fc17b8b22804701a4585804504d2154c360820d02620efc2cd8615163208ec6a58b291a8e2c8c28286350d7a2b2430e802302c6012230ac06916160114134855303fe10261878b1f05da2c8a1cec67f0721074617e82ff15922cb40e88a60851b0b741658b1e83a30bfc596845b05da0bdc58f869f164104c60e88a4b00d22c2c2cd82691a962c746a3803d164604c414686c103ee2ca459282fd05ee0f141198ac9164205f40b18806826309a40348b0b0b36352c6a3803d16463544596853703a2292c10681310c6a0bf42a4855316522c941e28a170723009c1e2839115fa11641f58147003231a2098c26900d22c2c2cd8d4b1a8e00f45918d51165a14dc0e88a4b1592008c2978b25189627ec2048459073a0b4417682f7163e2c8408b85bb02c604c430a862c8a5f008c106826900d22c2c2cd8d4b1a8e00f45918d51165a14dc22d852f0d061a1435e861f0ae62c840b1869f00922c7c1e282ed1652195e2a48d8c8ae7083411b824116322ca42ab83c50ae514be011826900d22c2c2cd8d4b1a8e00f45918d51165a14dc530853d078a167c5948549048207fc59082d105da058c2e88b1e83a301a4585859b04d200dc11e8b290a5e352c6a38b231b02083411c8b190aae15c435b865703a22b046cbc0fd1af1360613480371aa22cb46a58d47047a2ca436081f7164a0b4417682fd05ee2c7c5648b210b7600bc22d869f0c2214f41e183eb164e041c6ac406984f209cc58e404980d2000402480ef1af22b026bec2690aa236346bdcd4b1a8d35de53e8b5704ea2c8a6b9cd7314ee09ac53a4d7384ee09b45854d6f9ab2357e13485ac942f285c2824d5984d2352c0638d469aa30bfc6e24d4b9a9609ec13a8b1c9a972cac1368b3c9a8f29e453f826f14ed35060418d2c9a7f1b04235463989ba064405586389a5b12bc6964d3b81060432696c3370309259626b84db12c934962738dd29a3b04a407d4d1b83921e8a68ac0d901a200fc366810c9a0f07241bf4935937a12ec49a4d038332135267bc1e91975280e2708a028dc31a5425d86e099d704fc6754cf18bb61a3a676c35d06fd068e270812903450f6e2c083da99d704dc6b54939815a)) (q (ReplayFast.packedGroup 6 0x5266528149068d1846629855117ad03160f68293052a169406245a186e235b21fbc58507ee16822e8c5891a550406080808a8b9f15442f8453d8ca61a0c29e45cd943a0dec4fb447f8076301a23ec47d08fd16ee5fb8aa304ea2efa1fac9c507ea09b45e74595938a2fb22bcc57904ee09ec1368b728af315e4545826b153515e61378279150115d61708b9c83a712740e942cd8a960b322b9c43f131515c6601879315b60b84584455f823a050a2abc7b115490f1e1e3855716f209b45b6455784ee09c45de45379ae6157a222c43d1785052e24c814a80fb111403e44d989b21b4a02dc07300b514be0e58d3a89fb127468e4285850a3162229c58919550bb624e8a0285030bb4140428989ba313a051c28901450e8e27486c880ef001c03b4039874600e21e7c453079d0bf626f8d9284930bf4020814082f3091c0bc8248897f36ac6aa419f89ba067a1cfc18b12850bbe0a881b0844300cc6bc412185de0d1409086c4843b09e413d8a74843313a41cf4215972e09ec5434211842208545288231045e295210ac21114a62eac1198bb08423084410a82190436297a10ac21114ae08845f54211842e087c10e8a5a841f17ac046c08d041e2e5410b821f16fd0236108808d044608ac5d7421196ca2d8c1188b66841f083c10a8210885f10bc3e9445594da29cc16b8a6a85f71fa44158c93107505fe6498790810312b4040817e82ef37c402084bf098a11540a381770662314c17d8ca8897f01046f881bd0281036e1b680db1bed0fee19a84af038e355a1efc49919050f660a3802102b21ab2195c1e9065609121a9c0ab0c9d06ce1ef83fa82db32a41808466829704a465c41178662045a015c3690bc200ac68740cf8eee14bc0a58d1b019e1dac3b687470f0e10bc26c862e82d305b4086414b819e1e0c0a5875f0a2614842d384490eda1c0421b816916be19441ac8b5482d311243b68701001e006c062876b0a2614842d384370e6602b455f837b1bd61942067c0cf097e1c02067c76d086e05a41ec80cf071e06cc1a9873a83670f643b6843706d206ca1ecc7470d4214ba0b4c71902d21db419c84a1086e0e3c27e86a90c661ccc29b814f047e1d9a0b4c4a10eda10dc1c3838909560e3c19c84fd0d5218cc3998537029e05a40b283d90e9514de094876e897f12fc297c14b0ebd12fe399852f0a6e1e243d0853b093e1c6425f87688a6f14bc0c58cb30f0d14be68d87468a3702fc23bc35b19ed0ce61c3800f003e129c2748ca90a6e0bfe27482b484cf04942e281e2845331f430142039b42344a0f1c4e7194a18fc3728c9e8297099c0a5871b0eda052c11481e30eee10dc2508d0b0405099e3bb84db0eda052c114857103c71c743bf84370e76064426e81e2845308a43c341e38dae078c353875718e206941c3812502520bfc3b842438a5e2b5c16b82db15b108a611482431a1a1cca121c24304520ce4290801b0a361bfc39f81c906de03643978e2d0ea60ca4676826718b5090e12182298296148428d86f30b72052c19c85210036146c00b82290e1607241b780d905620abc384820b04ce0ccc6768c930e1908a60a5819319661c6a0a5c14b0e02155c3b68777038e08a4092838f086e11dc39d819118e614022abc38f02961db42b9855702960e3c3b685750dfe1bd468487068aeb355432586f11a0a29143bf45738e7e1bdc3a48571886e11622b7cb87173d155e1b183650e9111de21b838f08b311dc682443381121604323419f9ad236120a5c777066a072c257819f0866045c0e28d6502961d1c092873306c606c2219c37f0e661e1c6498d090eaa1d1c1ae8056833f1e1c0cf83610eee0cd40e584af0e6610cc22c8085187e355c0be814b0e8e04940d844338eda0e3c3bb83610bc217dc24f843288b30e1c3b18c9305ea1d3a0cfc77709320d843b6838f06721e1c2fb85e1033e021422c8d9506de155a22cc5e10bee10cc395419f8bc2126422c844f066a0e3c0e584af0eda114c00f801b1aae06140cf848d079e13ac25f85571b2a1cac39b83ad1319155e39e84338866370a1c7c38f0e5e139c3bd438f89b6155a059c36f037900a62fa84e71b6a32943018029012602cc31080f6838b07141c7455789ba1cda2a9c14f1afe341229bc5db028114ce24e892e85ff129c17f42f58bb60bd2298c35d11990bd625482f48a5f2b5c32682d505b22e62284c12518ed141626584c7092901f605e807d022911e63ef88f7019e269a22ec3590b5910262e58578880b010417e81f68803154423c43e189b630ac6c943af875a0ebc1f043c795422a1c1358a94878b04f467343bf98e236d21cec4a11be50e4e6028b02832f12646e14057839213e406c87a31bc2377c1c984cd032e121424980570a2e159c13382ae8727072406c87a31bc20aa415881970b290e460ec81d701b20dbc154438f82ae3502036c5f700d90afe1b285e1057e3412108c21117d50c8e6778cf0861f093c19f42bf8ce20afa17fc5db08d50afe0a782bf1931089e1138afe85ef02b457f8c3b03410bd609e846a851b04f46784241811234b211fc4a3198908e67058dc4846f075c0ea82468363062c6d98c6b0361089e61d8dd8830f061c1aa402f82a200ba0e8c5bd05e905d617f8e1282c7328c0b2415f863a2e1203ac08519c201d40be81551c1d045e0e58d628123) (q (ReplayFast.packedGroup 6 0x1bd2408c32706ae1fee1b58e288fa707a42988e0d05291ec60ac81848cfb04e403c45098cfa1baa016c9a9005a136435789990f621f5428482f68f6300b45fc84d8805b26c4475897f135e00b44d446258c4a26ba271c0370525136626c889e88930edc22444d9907e136427187b103321abc4cc8de10faa26a43e9896289b320fc4d7832909c61abc4cc89a901aa1a9c40283570f6206646f087d50ff614d46ee85fb09b2247412c89df03d2169c2a58293061600ec2af47fb8faa1abc4cc85ad0c4a204c57047d3824e0bda3d8c7b110821f4c3fd47b18f6226c46d888ea900f133c268834e900b1b7463889348c1707a403889d889c7227c4bf883f13521abc305815f1332258c194819109c5182e4208d0d1365138e27185f5107e03544ee86a50d4e252433a860a869b064c2fb836706991fa626784d11bb91f4e68c88428f6323a44d58d1913591e4e1838cff05311abe1f586af13511e261bb8bf08ee3093c438476b863a2c02357c89f034f1abc0d387930ed623ac4d88c77024a13741b28cd9194a26ba3b5cd091361199e0428666834f26640d386ae8c170d7436e8c710bea182a0d3c1a7107d182e65286010c1606443b5833e834f03543538c710942064426e87710f621e2419481a70faa343426e80d50d4e31c43de86a90c661b744a580490f2626cc1ae89211b6a180c0f480a71021069e0e480d9072233b40d380a700ae04440688443019d1ef60c889428f630dbc3c447938bee17d44d9479186fa2d4a3b5c24f0ed51dc63b8896702be210a3c4c4dd09fe1a946238c8f1aaa23b23b8cd0d19262082357c89f0d5e25fa069c0b707ce067406987bc8b9f15242e747639b5a254a357c7630d5d1dbe2d888528edb10ac067476b98e21b740d38603014e21c23b1c7631361169629585a5126d1da606089ec8ec71a844758d19135d1bd618d89208b47168c12e82988d5f266437a86ae88bf02dc22f46f58dea25fa084c2591a6e0abc154815d075103e605f810901f237aa37ac6f5113d1d562158753892234da37ac83f0eaa26c40cc8de10faa0d5c1b689e901aa1a9c36e8c710d4a323c26e85e10ec60ccc1bf89af0be618142d886f5102602ac63781a10ede1d4a37ac36d0ed21bd4617476986ae0db44f481990a6a09640f482c10526030405c8c7f0b411d4e2e281250ea51d8e06a86a90c6606646f087d5009224723aac83f136214ec47540db8392036a3a9c30706160b040f78d6b0b42272463f46af913e20fc06a86a90c6631ec4b1462781560682036c367032601b2031c6af0c4e018a3a7ce0b1a9108a62f9822919111d2e09d83d88b8307640ed8c5c858f13e416582c714421704681422d982208b45c74749822600cc088401d803a06aa39ecb2d162e09ac59f45758e921cf413c85748e930b4c16b8ba68e7b2a145bb827b17151cae0e58d668e131c2438dcb6b15251c2e1e387098ca60b4c16b86ca8e0f2f9c558827b18251bfe48688d906ca23ca364c09b0dfd028605081108b77026c4f940c98b760324364826d15711b265e980c984f609bc54b401d8032002c064400d801a00740a345078d92141a380c013000e051a35dc04104e506fe6b581be8a0f141c5bc407b857e1fb202bc05701b201ea341c6830d751bde0fb840500f115e600086f70af22cf237fc03301911bde0008b2a8af309ac58a421d8af2087458a827714fd15e658689fd14f1118e019822108c509ce2bc82728deb03ac06746f386de1162378c1891bc11b961368af115ee0b5c57946d78dae2b9c5e882dd17911b5e36b8aef05aa2f2a36bc2e305ae2b92369cae304f6299a2cacbc7153a09ec5ed43f587ea1652367c239195119761b3804484e71974139827d16d109ce541827315211aee35d8b7c8d93151436446cb951a09b45ba46c996da09bc5cb439384f2301446183928d8b09e455782d315690b6636286c915e60b645ee46c985be0b4c57846c596f2389456a46bd8032002c06146bb97f609cc5e046b9813631a235bc2df13a9085610a8b7885cb0b94579826b15cd1a7e0c989c11aa91a162a486348d071a0c5d0826b17a91a0e1378b708aa315446c6461d8d06187457d468385a60b5456e423b8476330a33fc03703ed141e2838bbc8c9f2bcc581826f15cd182e092886483fb193c0fe8cbd18ca182a0fec1fd0c9f2d245a182d305ae0b545ac8b1312362b3a30bc34b1bc60d42305cb4916260b7c56741fd83fa185c362800b0c9d07f602089130a2207f203cc1cb00f205f22e1c2c30b8511be27484a7195111660e38157183e349a1f7c60b116e22b442888bd0322136c27785f50bc20d9463684591be63364375846f093e12646528db50c1a22bc45a812507de15ac458467d8cee0d1a305c60b031632cc49544bf8b8a12fa305c863032632cc43644238396020c60482450a92092a1a6c423084a16c4066834d0c15018e0558062810f0cb4043848e8ce70cc45dd817c8ce31a9c57f465d8af22e045e28271154d196626e867d1851195e0a2855f0609194e329865717ca0b4c5c1465785c20b5c5bb465397de2de416d8bdc8ca32f845f482d717fd193e179886e8c9b129c24a428f8a9e0a3c31a464b89ba30f40d046478322139c49f86e88c7f001c6a1461192361842316c0091a6518a60a78da88c43064c4e7461d85be2e2230ac4dd04a9) (ReplayFast.packedGroup 6 0x49c65f4159813e0c74080809f024e05841bd8379159a09a45988159001604745a08249162209e413582db169e2c845a8858f1a55092613486df1b8a24642378b4f1962071613d8a7a82b32cc4566824902822c4401d827714f504566748502813f045404f882317f2045421288d0822b027c13184d5022a26dc0808159038a15a40c5877c82b30cd425781cb04d20ff40ac81df066a0c6c5c744d5822a0404239c26906bd100e33f81f7008205f21fecc93120d098e41f8115813e211419a81150ff506ee2e781fe82b3384c33f8cc311590456422809f136e040419a84af039609a40dd81590e56108c0418117001a12242468155028e06ac00780410a5e04546ba80dd053e17ac2bf8581088e0f1c1398a2507fa100c26a83450e1106ee19a84af039609a40ac872b0106120c0dd85cf0c6906ee350815904d20cd421181d711de0da41b581cb136a1ddc27382290d5e166c131868282b30cd435082690dee23bc1b483731246077c18d8b90813f26dc08081590c82211404f88ee82b321144db8101037605643ec41bb83760bde0c5874a837721140dd87a70d421dc20ddc5ed108a26dc08081bb013e23420ddc0ab09ce06ec016812f116a368c36d86e308e6323c31e8c6d03520d840c481bd11dd06ee055826905f213a411c82f706be15a419a84af02ae06ec63b8a891562329c1698aaa85ef1a84477415985ee056447842f78d420bda320c3b30512062c32045ed936e21140e385ed020226dc42281590f2108e625486df047204c23c8c1c711dd1d2e65989b6837713e44578d7903751ab6425859f107111761698a9e82b3062c69c82c70c6e117205bc0b70d5a05540ac845e8d5f0cc43a5460986b2381a080c60912a2040468c89528c13182408086af1a320bda3beccaf13011abe4dc896d190a2612304c101136e0d641b5825906960af42adc6090ede156a2f6c6af0fb10dd61ba85ec8ee31f043ed437586ea1e42212c42512d51d4662f8021188a21ca2f6cb4906ee3032163c36908410a6e1f18ccc820304044b44261988a09820bbc12502521a3c0164101858e0584093817712a623c44dc829b0666249417b835906da06646f082590fb2185c2c9805f001637bc616810114910a6e4dc812705360bda0bbc2c702c205dc46388f30be614cc01684a70ea2324c46c835906d609646ff834b0bda380a3a8c75111e51d6605387708ea317cc299802d094e049c0b08c93063a23641ac8b01160a0d641bb82591bfe0d2c0e88e0282ef05dc4a6469186de341a189c37d0d210a6e0cc836d06b20c743a84177936e05dc18e831282ef049c1b683590be614cc01684a702c21d641be8def159e322c0bb81411c0236ec01d84e905360b2a3acc359024e0db418e81990ea321d458043c9879208fa348cdef04b2185a2efc49d0d21027e350809e8803066c63042c7858e254440a88c70d4224c40c888b0858f0b1c41f85df013f31dc0598bfd07f603ac0728401006a033c04f45df91a223cc2b4cc9311b110063ac877d19261d42163c8ef04b20dac1ac834b144237fc1f685c10fd2066435086f5058e32043888847104617ec2fc815b0ad200b46c184010bbe152c14a4569894e380c2eb8a0b196a15a424a85658aca214a3b7c2010edd22d62e58c86907f20fc42447b386ea2f9a3a5c0830f661d2c6b248b1925a32bc498430986121baa1d9c0ab076522be06384e9143d05e60f481788d730e341d7467d929e044a130c26106a100be1b1802e8c032cd41bd878884cb17ec13245c3864e19f2143c2870d7113f62fc85c2844303f411043af89c213f217cc4a90c0105de17c8176870b0e141d745638a32158a1d3c50d074d165e4f48a048aab15542cb4075870e01d2017c5f5005d0e7e273839e886b10d452742b1840a0ac21adc35b0de9208606c88211a291db61c4838b0ed922b624185f0830f31140c3852a913f317c42148718b8a1b52432c32f095e176c09e828d05ea05f43d6886489cb09642724753821e260a34bccdf138d180609d821889770d2c6f28350884b34644b6415f91a6057c3ff437186e203ac3a9842485ef1a5c4c140ad95fe0bdc11380ad0d4e049425d838d0dba274c30040ad815a309457f48659c3a17c2421c451074613a46228c969083179465a8c451a4120fe4168c9310450c4e4b48313130120ee22889e318a120ae21280ce8d8f1b7c36342678ad6099c232482183ae0764154481988ca160a408c58d0b511f3e2f985328c1f033c06b42ed85da0c121d9c0b10f9d0016002860f02a60ecc23d46b58b6616d435a47c18f82324c3e246098bc218223eac10f13011d8e14e82448dc3056403781848c17020c2aa860a85db3404181404d89c2013205cc0b9018231fc6b6404d809a1b8417646f583320dc46db46af9a321e9a34bcc9312d51a366858c288aab075c0ea824488c31a5c23043d38bc213cc687815107a50c266388677061113964f2885289b30a5448f82988047155401143098dba0c22259c3ef124903e6097868c81cf0d6c07c40e181c2039c0104309868e0c24652445d8966250a016c89f1352136401686a10d5e2664272845d0faa02b457f86a718e227c4475445d805a136435088eb09b200b419a87fb005a1abc22e835909b2072c4cc8811066a062c1b587630162189453f8b4f16ba00741b48dbf0e56))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c24c85c7025a001432f825704fe0acc405832501da07bc65a84170b41107e21f8437106a367c41e40d187ee1d24068434786de072407a433d8be600ac0c8833d068d1066194802b024a04a418583d58bb600b219ecc6f14460cf415e85c50b36093c3c940f5805603d21e9c5c50bb6052c01643c1834205dc4bd4385893212843f5436789321374129435d889e04a41d78699078205921abc4a104a50d362fb8412821f043c478425399223412128c85f0252200207dc49b01f506a60c884e706ca17cc68286eb18e219dc36e8dd91b6a1b8c6438603015216ba0d3c3670be6137c07dc1510bc2113c27980fb1885067e34a86b9091d02f60bb81a080d312640d3405793720d9402b88f1032217dc21040578ef61de4379402b805626d402b802b136d015e0158057017a2114477882b00d226a207dc151089e064c24d83ad08f612f4322841f17e501a61ae894d11420d5c4c0874b0fae1784273819306ce1dcc2f984f31a0a1b9c3758c710cee1b743db86e3101e288c128825304ea0e140d48069131d02f645084e706ae2604477819306ce0d744a6865d1bb613d40168643024a31c467889bd1335015e015835713020d744a688a109ce064402b87d7128618dc64783571a0a260202bc02b114207241ab898103220d744a687750eee17cc1b989dd01a2266c05e805681030f540bb402b81f626ec22c882b005a135c24c844f01020d5c07d84ef114e261c47a81910bee0d9c2f08c2702a200ac1e98643033e10641d5860d085a0d344d2408188b2055c0e380fb06ba254c1ab88a70f061e044c3836f17f22ff40df80eb0fba04e4040856d0c71116607d88a710960d5c4c38d0d1375104e2168dc2834f04a440a40fb81f60d5c0d3898911b6346444441a786ba0d5c4c4875d0ebe24cc44481a7105e0dcc22c41a78be6136c25080d50f821a9c2e28c71100a25ec0bb81a5034206240558de10f8d06560c58dfd0d4e31c467a8db3024a33c40d340fb89b61e1407d8d050dde1aac0ca882b185200b20cac19507e7363c42e41959a1234343ff40fb86ba136c68283650dd61bbc63886770aee1b743558a230b3620fc0ab81c707f631dc4158125005a126423a80fb085a0e341f988590e621ccc44c819508c6104a42cc59b03221b8c0d480a704ea104c49e483f86ca20fc1ce87ee907f136c68286eb0dba288c33b8c7106ca0d740c88d0d0dc6205c13a8db487ab17142ed83d500591e163c288f7032618841b1884d193a00b4415c37b10c91e161ae88a912aa1e143c3882b0de62132415c1910bea12844ee84b1102a267c410c5c502ed205661989408d3f0d8c34f480d9112280446d47c189b631d23dfc4c5090a20821dcc20707711ede22784df0c1919c640286708f4f062c1b18c9c8f230c34598477d825229c23b8c8591aaa2212343c5f503221a1a1eec5f30bee222a1a6c3dd06991dae64288828e9736441cf47098b3e2392371c5f706791b0e6478d6082c71274094816303411abe24e812902c9035e06b867c870b17242e3844f09360e144c6455389e6154a344c5cf1b19092622882488cff03343ca464d86d22172320c2bf0fe106fe6f881be8c6304a43188cd48c7f1f8408787e68c7b1f7c506884c88c3137c230462d885e1f5a312c407089917b634085d48a730bc457a43f787120e2c415423594de2adc22d8aba8437085c10d8c1081e714e413d80f307ee1b0c15d422f845e2fd45f3823514b1177e003801101850ade15b88468ae7130c6a2456988a2193224ac62513310fbe3f98061112505ee0bd816f0929070e63f81c282030404126423387de21aa117c23314c608bc6084233846608c452e4103809e040a284c5090a9b10f42b9442f885e1f42081c103011d14263df87d08a0715346a744d58f3a224403087ee811700cc04544a38fda0afc43e4425857e21521fec10f0fe50f26452885b021e221a1d9c887021e2292190cd0510ad0c6e44588ab021e217a184c9b50642253216dcd0511b909e6288851f0b5108b603084a30d1218cc1e442199a0a0d9428441279a0a0d94184411580022d5a082c0331a62030a04fc09f12d10406019880c813f056404f8127020205840a2831a82030864080809f02b205841348105022a16b46588b5714fa0c841d9411584d20e8c51e8b13166609ac13c8b2314722d5a082c09f02c2086431684a702b204041348377020a16b465883fd1482032428885d70dbe01043db8ca90da23392082c2db03920df404f8161043227fc31f810102b209a419c83a3147a0ff4082845f023a15bc5c385eb049a045418e822c8433027c0938159020209a457a82190b5a2c1c13c827b04de2b6c537878d15d10c862cf899a8433027c0938159159e0df4580832115ea0b6c0e484a7020209a41d1868f043207fc2e285eb15b6045413b824d020a29ba1d9c0b113390b6e04f82db005a177c4da42db813e049c080815902c209a416d862d1a7a0ecc53e80ab0fad0ece134862d1a7a0df41fe85d7074616b41d9870714822aec02082d70282047455543fd84d228f45208a391b990b6e1348af505b6031c1d98a6e85b709a417f86df15b60b6c13b840b14dd0c6e567837d0ed50b6e56d8b0704f22bd2131c3490af105660ac8968822b249445b892703160452124c9e31021056604f8379063a027c0b08159028a) (ReplayFast.packedGroup 6 0x24e09c8092834b176418541538b6a054a02dc3bd00b5065e1b08d60815b1374056417f827a0cbc2ed82f5051a312c185416782fe05f20a3c29d052903860ed81d50609023e2f483cc80c7137421f806304a901061b781be800b0dbc00281bd0312071c0ab8041066230540b3808f00fe0384092821281c300140e381bd0312055c0e08df109ba069463886a70a0218542b687670eca0382047c00502ae13740c2817d092e04946794041800a0cd4020404f806e2512020c36f000a0fec63b8035095e059c07786a1038e055c27c81bd1be207042628189099a013c2fe808f032e051c02086b3011a089c494890904ce24420cbc005038e00ac1bf4187800e004c0a0417f830212b4047800b006e0b3a020c91b18a6010457c4167800a31dc1fd80350d42071c0bb816706de2ff46f8826502fe1be20b3c177000a31dc1fd8035024a0cd435081c702ae04cc1e2802d0932059c1328bfc82ff1c1464986fa82ef2fe4002416783aa149c38287030b4203de2e2846081531794691404786fa0932002c0f709420354354863302ce011c002896e808f03dc06a86a90c6612840b3817f05f600144b8819906de03dc06a86a718e21a946478197000a13e42f985e10c0a16c40bb80eb07ae34dc61687550eda10a424284890982133c1f483e30fd22dbc63f844d01521b341cc839b008e37d470081d10af6174c0c3417781aa1aa43198049029e1a9c36e868b094213741c8802d12c2240c21b8333194205dc11f81dd12b60e341ca83f912b905de09284a702ee11ac19f895c872303543548633029e1a9c2bb84a10252052c1d78daf0b8a0e3418c81dc867f0e3449c417f81ee035435486330942059c17d80f7000a05fc07b84a1000a1374129895685f703dc06a86a90c6612840cb800502ce1f0a12fc25f0c2d07760b2823f00ba017c4ad848f120505fe06a86a70dba12844ac8973088a2054374882112bd054e2d9850b02a60ec423d40f790960cfc0bf80f9005a129c07b836d032e001426e884d03ba2aa435386dd1446321c2e282fb0c12205a17dc0ab0d5a1b54325417f832e1e3a07bc82f0722129c19f8191000a05fc11382fb09d20f0413380f7093e12c468888148783324c427417f867e065c0bf4391867e00b424c83911066368c4184391867e04be0978658867f0014412433d96b62d141868b4c832f07243d1819701aa1aa431984a1000a059c19e8d0d12ad0cf64b989590eae0acc034802c832f07243d181c9000a0dbc06c839101a210b40cb884f1066209c38e833c832f001426e8197192620c438785f305660f7c01641978bc207241c8836f01b20344216870d103a0acc1b285f7032e00b219ec3e105770acc01640f7903e20dc6498828815300b440981290c4d024e0f7830a805300ac26e85f501aa1a9c36e860318e21a9433a84a1102a04943e085c5139a064427780a9060e0af419f8275012600a407b83f10cb617ec33182bb144d0ace0e4836f1bbe1efc6f040f581ea1ba2054c4a109ba06442fa84450962035440a89cd0b8a1a943538125015602a418386750dba0af430185af067d05763758c710cee1b7419e40f581ea171409282bd060d03d60c88db50bea180c3ac833e817b04941854005800a035435486330d4a323c29c80ef09420ca41e9814f009202f4134815d01ea07a420c85a1060a059411f85bf18c618f4682897681eb24a449581a9121102f629c800501aa1aa43198049029e0f4c19486a718e212841b783c1017a03d42c28165047e017430682b30c4e204a306c387091e1d9a2c2c125025200b425382b3070e11aa05ec0d50d4e31c449488fb015619c405e8910878303543538c710b0a261c49980ab0ce20f022c2c4a109ba1ef44a98445194a05dc49e4539800a12841a387dd12821a9c36e8c710d4a323c3ef85f3005613741e985e11a0a358430287c702ba1eec69287d10c0605dc2c28cf91aa6068418686b104f62f7c29c8b7a8bf7139c34345a180562452167c02b059d0cde015861285070cdc1414473805611ca0acc02b02b116761b987b28b3300ac48b45638056242a281c02b0ed1109e0158426864b00ac192408b81fa022a183c02b060d0c2e015830a860b00ac182430380560c0a1afc02b06bd13f62058502859b00ac166447f805611fa25ec02b0d0100960158024896f00ac62b43d98056251a0a0c3d9028111d6243884088c700ac3e942ed80560bb222cc02b0ded0b9617082e4884717942b144218662108a20fcdcb0d9507f616881fc882f139c4a142b3894e0ca4015836f033206cc4f4827f092632d469b8ceb064909fe27e80ed0be105761ad84cb06de166416087e91276096401589e9033213e419483d304ae099469b82af0552124c0ae83a90ace11dc4ef8c630b2218941b8426581d6033c6b54257805607cc185803b052506ce2fd8d88800b1c54426871906de1374015884b068e17cc3c785e1000a09a40d4882f04b2166416081dd0a021a943538c8f0d1618142d882af01d635ac41e81f30ed206cc41c41dd8f1e107c7084005909a0d1c2f0878f109617cc26e8817015619c441c841f0a0218e432586a50d4e1aa44178c8f18e2198436e8605128631bc51185b10b0a12dc0c6818f0b36167413285c5105e066409280ab0e2a1c5c389871909de00ac1948cf106160c1c01681dd0582)) (q (ReplayFast.packedGroup 6 0x246c43784670016389c672404389520fb412c8dff0696010c0e885bd1c4e184426c846703360a4c205883a808737fc2548131195a314c02185930526012c14a409986b20dac2e08b0507da09640e68dff0696129c70185d30bae179c04382cb0976024408f8c450a0a024e1038564810f09646ff84d90c2232ec05f80ff057101fe09e84a90bb605fc0148a1909263252014c30b00520c1a034c36b127611a2031c02b06d6096429a893b05d60ba41738cad08da0a5414984a509f9012e205809880530bc469f4027804e261c013800511b6024c013c027010e012c013c19100d2009c6848029044e267a014c0271a120154014884d0fbe072c4328c8512e100a6310802780d2009c0c88227000a2392013c0050052009c64988f6805301540028329005204bc031886480d301fc4c3807f00d2024e68c898880ff01fc03480879a1226ea03fc09300d3001446d8069000a070403f80550952001413380bd093e2382034c055051a021c4c3808700d2015400284dd0bb633c4232846f024a0e3447a80f51a12095421f80e3109d021e02a828d000a0fac02a84dd0bb633c42328125010e236c0ca8d191065038e11686a8810f01542538005017a021c652849f0c6e1fe42388836817b12c44388814812f127c3e0406980d22624002806911ee26ec049c055171a049425f868e80d301540498d09012e34643e48761077601a204bc0931a12025c6d88830812f3464049c00511b6024c02a84e908d200140ee4093800a01fc686880080ff01fc0af40878942205441084b080ff015400285db19e211940928815093e12843fc4069839e25e2031c1cb0f51009601680f90049015601680250db200b401280f90097001447a4025805a126426e8025009638244b8404b804a009e00288d2804b009c012832f1375009e00288f5004b00940c58069064e021c01380ef005a126400284dd09fe1a9c6388577073e012c02a836b0f0e25540a882590a6a330416180cd08f20aa415785670b6e018c2ea852b133e07d405e869a80c700ac2d2405589ba00b424c8e09004b001447b808700d217cc016849909ba009c27f86a70dba15dc3528c8f000a018c3a087450bc218142d88025100a025c4728a1511cd00963a384af06d60c9c0258123005623240128b0504b2214c15780f100aa01fc04940978932137427f86a5191e17cc2f086050d4e1b7463886a9089e13bc20b862718de063c0c6812d0b92171c0a9409384b2048c429805501e2008421987aa80ff025c2cb847709960a440b885fc80c712bc2f9836b09ba00b424c8327004e13fc353857700961b7463886a5191e048c015800501d21d1c2f086050b6201fc03180e31191018e002874706d600ac26e84170c4e018c6378189024a22e42e281b3064a32d413f407f805a126426e802709fe1a942f08df3000a10fc077844f0896239c2788311181d011e19381ef012601fc2f5804681d3001447040e384b20abc07180e9004203c609c81f301e103d66848994810f021c016849909ba13fc3528c47029a03d4687895881eb03d40a6c087005a126426e84ff0d4a323c00282cf1a0a235a043c08701ea0cbc4c4414b84ba175207ac7a7005903c6015830b0d7e0a52043c087000a1374016849909fe1a9464782db11f1021e013802d0932137427f86a718e2021c03483270dba1a9433a800501e203d446d40f1800a2322034c02d0932009c0348c2901e21e8442640f18d5218cc3538c710d4a311c0c58129029a331c07881a280d301a4002802701de0734016849909ba13fc3538c7102961fdc0948627117e354c18c8b04832f0734582414b8652001401380ef039a2c14016849909ba009c27f86a718e2001409781290c4e2322097c0050ffd01a60168005025e23543fb8069119d04be016812f005a009c24c84dd09fe1a9c638808702960ca43528c8f000a03bc0e682db032e33b20a5c0051182080c3fa412f800a06f446f4087800a13743de88da804f021c01686d9005a021c01384990f4225c2043c027005a001447b800511ea12640028da311a5016e074805a80cf00dc01a830a804f009c016849909ba019c70487de80cf00143d44027865204bc01587fb09ba00b424c802718521a9c6388e0914022132013c329025e00ac3fd80268097076c0ea82ec804f00b424c800509ba13bc01388f904a2200427f85e107a6053c67c86a50d4e1aa445d85770c660ebc1ae838d010e238a013c02d0932001426e84ff0d4e31c43ff8129029617242e38cfb11ee126426e84ff0d4e15dc1d786a90c6604a40a78165004e33e41c086a5191e113c00284ef0bc20d7430286990ab2012c033861b0c3e0e0c3a086b48383070447c41bd900601a447c412f805a06f409782fb065e1b644ac432f9b2a00b217dc12f037a00b4167c499000a233c46f8da311b9077664988d28383324c46a412f837a00b466b802d0382001409788d682bf00140af41c186ce00b20dec02d093200140de82cf03821e943d087ca83830ca401580050382237c0c581dd19390b3e167802d19ae001447b42cf8d1a00b20eec3611c5106f601681bd000a0b3c61486a718e207740028d0904062002167c069109a01a40028d090ffd077647c8a01109d07060028c290d4a311c68788da837b00b461486a718e20014406882e81eb00ac26e80f51029) (ReplayFast.packedGroup 6 0x318c44740ed8172010c1b780e5084e071c049802f09b603b407c86a90c661a9c36e86a5191e07a401587ef0942053c44485f51a0a1ce439d81010b8a17ac2ff82470b36081c0a5829482030c2c18285a1024a16fc0b28c6307dd03b63cc879f06ae1e2a072c0b90126038c07288a50946221a072c0930172038c26d87ef111204bc15f88a881c70dbc0e381a2818b010c0f4802f0b42119445984628173024c02180b903d2038c1e480c501f1038e05c828302fe00b40ca83c8818b1a9464781c10642218205cc0b90183216c452888700da21f205cc4db01c9024e021802f06b20dac2e087e904b2379c6ff809303321a8437a81b30bf2004c4ef8477058202a600c8513019e169c2038370803307a464d80ed0172155410381010b4e37a42ea83991c2a0c2a009c6f50bf2132c0cc81b304b237fc1f680190c2e004c005801f02b6031450580ed040e02a45214093805e2c140e6835906d61704021805b00d200b44508c291152366c42e405b9bce096451080190126185c16584d30a32149402d859701c60a5414980c11165016e28f851900b608142dc88528127007c1f68de704b2002c0cd8155023a0b1406281b31aba098465a809302f5039645481bf10b9038e4f481ed03d61d42045c08b09220ef434e408b986a10ac26881c280c70bf4016404380860584031814d039a022c00289228087018c0a6808b01c6018c0c68359029a010c0e640e3838e001440440438086038a045c86900c705341bd8063023e0534002808b038e077418f80e5136e26d4002826903522602072c7db02461f12045c36f038e13e470286f504b2042426184cb037203ac04580e50152112c00281c70fae21144d0898f00be10d2072c59109c9022e072808b1b9102a625580a8823f018c0a681cd0086080c08f810f821e26e208fc063029a0734021811e8407018c0a681cd0086073e1b58de7057a047c4dc855b11e1047e17b88ee8087009c02a836b00d2010a07cc94109421fba031c0631141022e04584e280c705340e781cd114e0dbc3f7811f0be6136c250831f04a6250407c86a504b219a4647834b057a018a08fc79f1156136c08f41cf829a071c0dec85d037a0ecc0e0c8a907ba06fc25a82c6837f363c44441bd914e0dac12c834b057a22a431185f30cfe0aa20b8c17110f5053601781bf029a219c0fe818f005e219c0fe836d01c5053601781bd037e053401787e310d621b425084db04a62c1443141bf839e057c0e0814d005e077418f81be83fb05641bf41dd805e2124423882d0432324c27381911a0a0af441186eb18e21b7437485c519c60c1a0e7c8a1038305340af802701f200bc0e087ef063e0dbc5a58365115107060e088a90a7621720e0c3fd0fc106fe0ac8b48831f0dbc0c6414d831e053401781bf0ef21dec4dc8b050de6043e0878982837f00bc0decb05004d063e0a6818f06b2009c0ac418f829a00bc582802706fe0dbc04f8865004e027c017837f06c2139c17b88d902ba00920a6c02f029a1cd439b8b050de60c6a0a6c15f031e22841b9814d034731dc1fd8bfd1be200d4075851d04c9053626d802b11120fcc0a6418f82be00bc1bf836f031e0f22047c08f0ac106761078304831f0dbc0c78865005a065626d819507e622a20cac88d191a215a0c7c18f029a136c1f9418f83fa21ea0aec15d1a09063625980270465057e0178b0481b312042488184809723c402a885e804b23e4479802510c100be025802f065201ea068c8d91a32261203dc027013d00be19480d100f600bc0e4833502be1f94392872311060d942f0836f037e0acc06c874910fa2594250834c82bf0cd409885f502be14cc01682bf0e760aca0afc7f30de232ba017c33501a20c64098802f031a057c43e418d805e04b609684db1b1e05320b8c8831b1e2152068c32900961ca43938887111601ec43d83350fce223429d885706de072406c82b301a200b4216840882bf0afc452407b80f6012c0b8832902be0ccc0138901120e38b4493417180f60ccc434415f82be0cd401383331011057e19a83330fc5054e002809e805f1fcc3f0802f0fc905363b58860825b109443040ff8fe61f8403687e4805f1784017407b80f60ca407f809e80f703fc025888706520cd443e807b114903fe025832906f2009c19a80f901fe04b4098c8ab0c822202097c7e506ae220a096c3350632136c08f812386ca0dd208fc7f3094236f402440ff8f3e1e5c15f878a81f31f9c3cc888b0942012465b894081eb10f444c40e981d2219a078c25909ca214c1e885030411021e50789eb08b6284a00cc19d0032097a025c04b06da06641ac83290625018e0a785e101e1012e1ac82590096018c194809e80c7216c1b5834b057a2294451831901dd012e1ac836b04b20d2c6ff8333009601540318335094e380c26c854b0ba6322c04381cc80970cd402580bd9156217c29d87f080970cd41ac836b04b20d2c15e8319009617cc05e87e10942053c2f089410d4a19a464780f1862a1dbc30240bd86b20dac078404b86b20dac12c834b065228846ff83ed0b820ccc39d87f311061a4c01684a71c0602f402584d90a96174c0e88d29188a0a4c5eb80a909f903c612c834b057a03be0a883690cd63322074c86d0fc614ec42840e3924e22dc4338d19124902f61ac82591bba10041a5404b98a6))) (q (q (ReplayFast.packedGroup 6 0x176422b824718a2051a025c1e9121e158c12d829d05460a94123876d0bd633bc0544045805e0dfc1b5806d00b6013c0928361008a012c0138289021e014609180a4809703f44504045801a00bc1bf836b031a01b4001805b009e02fc2d1890f008a11442538137027e176c19c83a3012a32d408685f100a2023a022c02f06fe0dac036805b06c200b406e8027008a138409182b700950376016800d017e00bc1bf836b00b60d8408880bd070a03ea052c84909ea23ca036c05b005e0dfc1b0836b00f6030406b80fe80b7013c084805b027a04d409d807b014a1c8c39c872700da1c7a052c00d005e12bc3708095014a02ec39d87290e4201b439240a5801a00bc1bf852f023a043202dc109001a00bc02d8027013e04cc05281db03ae07540ec8529033a182c0c640a5801a042402d8027013e170c0998003009e0254052801b019e0fdc08d844309d60f3a052c00d0266170c04a802f000612bc37080bb004214bc086825b00a20a4c14b81f5060202941e885470515029612d85a307ce32d405285f1099a023a02dc8a1001a016c2e18133021200bc1bf836101ba076c0eb81d503b214a40ce860b04650376076802c812b0374307405b805a04240278125018222a41ee88a70cca21fa027c02f06fe0d8402d8109009e009c04f8cf10512043c09189b6809f013c084805b005e0dfc1b080950bb60c1c18582bd03d2063407e88a50fda228c42d831f01dd03f63f780bd073a038a04ac04f021200bc1bf80c106c2025406bc4a1024e040204ac3610fce1f843f987f10326136c04a404f8212016c432804e80b700bc1bf8361005a042402d80d701fa047c45040fd804e0e1407e81279be6038a08fc4e1008a048c3a9804a8223113c45287ed1146216c44384f307ba053c24e85530326358437586ef0f6e19240db80cd083a0442022c02d109201140124111823e044207dc0e3005e106c1bf40d7805e016c084802d001a0dfc1b08c3701ae03ec45089b7136a1384091c15d01a103ee01384d7093222a41ee88991122178421c40d7805e0034084837f00b6170c61b8133097a00b41b080ed02461384093804b130626444dc877b0bee03ec06b84431345049e27084bd089e26dc0ae897509361d6c46c8975131a035c1d6844312f9048e45288a310b61cbc443888f01ae126c0d3811f8886226a076c00d004e135c24c88a907ba1ccc2f0841301ad016e084802d009e016c01380fd01da03fe07f87e681db135c07640fd805a135c013888b0096363c45540ed82e233446fe405b81da027c02d888719ba21f203cc88d0fe63374441404f801a00bc1bf84af1ace01e40be81810dc206340428155023a02d408380fd009e1eac1fb867d011a145462a83ca823b243c465825b05460a943b68cde821300bc33c40e584521fca071c88d0fe6270c430409381320152023c0470a121f5a03bc57d1475019e39d80550efd016e04f87ec80af110414d404d8faa26da023c54d131e10ec4cd40438f122cca00cc5cb0256074a009c58104820a0c04483a11be9003602680470032009c021800d002626e40f4884708321f640a78983005e34143768633047e26442c081e100ee017403386af07a90066009804700860034015804d005e015c1b68005033227a43bd801880af004c01781968027010c0268047001a07a4141817f00aa004c02b8982808f0134453401986b624ec6f389df08ee06cc2fc82c10031004e006804700850036026800d02120dac1ac8012801b013402d800d0d420392006c04d01260034071810981da009c080c1311115038e1b58013808600bc1bf81cd13d200bc3f48012812701341ac805b80f6229a006c00d009a016c0718093009503b604f88a280b70ddc0af400d80860134017837f001a071c0ea804b00b6024e0498055013d024e0e088a2801b010c017837f009a0314076800d02e6093402d85eb012503b60268043005e0dfc0e3804b018a15c42f5823700b60b24462861d121a009c0e040c5910201544b540b98c7e1fca054c1e90cae095c01a8762814f222442e806d1151024e2b78ca70ae101a603987b0809b024c021802f00d2009c05481e90172038c05381e100ee019c2e285db005a013442481271059019e02181e9005e0c2c18280671a6a03142af40a7805e009c0f484e70bd60c2c09289810bea029c4ed8ca4817302a40498069004e010c01786ff03d202e406840a9812601ec034c06906b2010c0178b0506d617043f48de713be11dc49d82c30582011c0e68e05036602a2023c35906d6379c16185c1005e2c1400184af008e04046b885990bce17ac2ec81e102f205bc10380ec820300bc5828047095e0d641b58de7058617040f4800302e605ac19581e11b16081c2bf85e901db1ed462f826080d301a404f809280d3024c0178055000a03b4034819681db024c02a800501cb0d64021802f160a0dac2e0805b0131029e2fa819103d200ac0178531052a029c12786471b6a171431b83050cea241205cc0e5024a02e2072c14903c60af42e28304817317d40c881e906060c2c15e85c50dd2191c36d80a70cea0c3c2b1409381720dbc0498043005e03940f48427038e03b43cd88a5110e1fb42f083651a0a053c37586ed0aee18cc33681010bd6176c123802d0402137c24e831705d904060a7830b060a168409285bf047e) (ReplayFast.packedGroup 6 0x108206dc00300c60d7c1bd80cf018202ec01580db0aa21bf46bd8ad106860b545a340db8006018c1af837b019e02ec5b082e305ae2b445a3801d068635ea00ec0c100061a14202837906f600ac063801d1962020c24184a90be10326001806301920c7406840d7894e1b1a068c45504f62bca060c0c1019f00ac04840c18176000c03180bf0182033c06883350a0e08541bd80d681a3000c031837901a1033e06080bb0006018c18c80cf018e072c2bc80d7850e1b240be40c18176000c031837b043a000c03180bb017e0de406d80c10686035c1bd802b19622b1c16a8b0e81b702ec1bd80030af2018a06bc0bf0176000c031850701820dec58840d18a8a03061a180c0819f02ec05240c98006018c356812b0929030606082870192033c13e845d1541033e5f182d317d9032613b86c481830e4c16c40bf80060d7a05dc0030b5902e6015828f19a621e205ac70b0e3502ce059862d086210dc4cd40b3934210bc21e8996815f1ebc54c40a9883e37545c14099852a0ed4031409381260dec001806303b207542bc85230a2a000c2d440938006018c29181d903aa14542d483b4812325a4040c0910102234a048c00510fd02064b789711a3221fa037c00f03b2369a00ac01500de05f4008c00f0022061a033c24b147e091201ac2531111007e29d88a880370fac057859f0b5a031c55c4017838e003c63b8335024a005c432802d09321bcc39c80e101ee1cd200bc00f0d42006c007801f07f631dc01a8017195e0624059401f801e1ce4379401b8e4e1bca00bc7230081001e00381570d420c9c4df81390b86059a007c5210a26000c04c85ab1832024c001801b0a42144c04c85ab183202040678389071614a40078067003e025421582a107ee005c29f80db13e613dc0fd81ff066614bc213810b049617bc2f480908127000c04980a58006018c1bd821c8133019c06784430a52003c00f809507ed019e001800f0036030c067801f002e0294075836f015214fc6fb806700061484289809880cf029406780eb06de005c00f80030036003c054853f1a6e12140cc8067070e144c0ff80b502861574261816c816b144c001800f03fe005c00f801b015214fc05280cf01d60dbc69b8485070e02d4179846b0eee015439940b58a42144c0018017003e006c00780a90a7e16a401580a506de030c0318067070e37e46728573056a19bc016873300aa0d4c3be87108153148428980030b52000c007801b01860202052c003001e006c06180a50102000c2908224814b000c03180670a42144c05485a9014902a6001801b001e14844f980670a2607fc0fd81cd084d0296007801b0186073410e40818006018c0078513011e09cc01581fe80cf000c0318733014a020400785210a2616a40548067005607fc10e40678006003c289809300ce07fa054c0050eed02960e380030102003c290851300ce07fc04cc5a90131019e1c7838705ea00b403380a500aa12647048720814b1cfc3978d190ef502661bd80939482018a047c0c90532018a040c00f0036000c0614079804a018a038c3e50b1a103a036c1f1034901962c084ab00ca32d41dc4065865a00ac65a85ed009d018e4a68877000a232443b818b12a632cc4aa405b863a37b2028cc410f71013e196827e80970dac2cb402f805e220a022c9cb0a86199a017cc2918721f342e5887e804b290463383b480331b7c367400d87462062001c00d005e00940e480450006228c1b781fc800701140018159008a0094001835900560034452888710fa1cb439782bf1a0a1fb437580190dba018a022c025001a05dc4538003001a00940bb802b10fe012c0228003001a00940bb8359005637840c48caf0e7601e415d404b808a000c006802502ee0d6444687290fce1f3c15d4045801a2fe4012c02500060d640158159018100960018359004e00ac43f800306b2009c0534003801a00bc3488002803331dc09a867a80070064012810f004a006400181bd00f60a2401789b70dfe048a012c019039e06f200cc1bd00aa129c0138003001a00bc00c85db01c20dac12c8de71276095c16083371952025417883a5055e35341cc8546803306f402280268007012c4da800d0006072c00c80250096016c273802f0dfe0344027808100a1013e3fe8d191091012e01280190096009a012c8a10032003405f890f0006072c02d80bd001a072c05f802f009e07a42b1807104b6009419c8322809f136c02784a112821aa431986a5188e03a40a7802519e2176c232812500ca1dc2012c4db009e1284016806d10ae094c012406d991a22341b180e280b70064025c00d017e243c28d836b01a637ac65d8de703e60b0c16080f1012a27d41d48567002e039a00cc01900f622840068003003201ec0e5805b0171006600c809f003201160068003039600bc0494019801a02fc00181cb005e011443e88a50fda228c00c8099005900662f98a29003101160068003039600bc04c800d000602fc0e5802d09ae30a435385771bd6166c03680bd008a14ec025406d8fc203943f8405b820204b406b805b06d2215a02dc4db009e04b4446404f8fce1f846c787f2809721543a687e0808b1fcc3a6888280070034017837f009e016c036836b008a07a4038804b017e02d408d8003026e176c07085a10a4a02ea001c1e9000613ac05489e10bd6)) (q (ReplayFast.packedGroup 6 0x9c0aa8d40804f003c010845f0d75008e006833101061cac00182d100ce072c1bf829d054e14bc006833103960dfc16880830906000c03184af0d1200742d683b4803b003c006833103960054041872b0006019c63c811702aa0a9c22f852e801b0cd40068869039600bc00e8865013d007601780290046003c0138093003a072c0018063016e1fec004821c805f00a40e5802f00aa07f2017c00d10d100a61b5800d031d008e0008e28803b12a40e580030806170c09e80290bba07ea00cc00103960dfc15280030b5a00040e5811500c5003619a820d0396000c031800d06fe006436084030b8607ec287854f0a92008c1088085005e007401d804517ea2eb410f859c808b086c0228bb704622eca022c26f175100ee00185ba803b000c00e808e805f0844106800300c6041c081808f0e0e0a940178231042e2a3c5da8ac5176e03cc5dc402f97ea087c5d64023801a006410680030396100c2e181fb0a1a1524029822e8033072c006837f0006018c01180991482026c4f9850f0a2e026c0ec820d053a02342c1866719c201d40be801918d1008e00185ad1396072c10684af0dc2082c0468cab008a150c22985830a46163c0c282ad00fa00ba006c373001e08340018459001a284404681cb0056024c060835f002a12bc02c820b0bca108c06980b705f215a40aa8696801b003c01581cb041a000c22c80c10126002400a835f00c617ac00682130d1e0554011845f03be00ea006c00f039617ac106800308b200ac06080930012005414881e500c6011c228846f001a02dc17c8135074e09cc0378168808f000c1af86a1041a116403180d1005a008c0ef8031114e172c5d1403b84e60d0c3298575042900be0aa8094803b02844f940198922121468f401185a2027a004c00306f600440048cab0b1e0dcc031853708a600ac057400b895e17c2004c003005e00441bd800100c600ac004801900450026007800306be00bc008837306f6272c13c800100c600ac049859b0076002436f88790a9e0a3c05c800b188a0bfc51b802d003a135c16583550dae02ec0cc812b017a03943f0401d914a228c3e787ec8013000c1af800300c600441b9802f139609e4000802b0012174451b801d13cd00261e380a9016a0b8c17086d10112002456a401d801e091c102802b012613a41d184a70e9e311444f8c5f09160d542f886d1003900ee001802f00220dec00080630056034400cc4e9094e006429b40318c9a22a2017c003000200ac2cd82850b1e34ac2d483a306be0d0c068802d0046090c0a286a110ba22a445088a709ae08a2011c02d01a200ac062802f10f900460008003081a0ffc008858f0146032c1a48d2b195611f42f8848709163082008c02b1b820004205840706f6000c0088d2b195616a4296802300020fac001806300622cdc5868b39166200ec57b8c0105be02fa01dc2e5017e2cea018c00107d6000c031802b0076011c1358b2700622f441728090806309ac111803115da2bbc17280be806300c416f80bf03ce14f45ec40478006018c0158b1101222b1c171873c807700ec56f8ba517260b8c048403b84d62f3457582df0121008e00180110b5200ac000837306f6272c1d181ab0e02051435e81191a8212bc105818504420aa2008c02b1b8200042058407081a0dec1f58003139609e428785890b1601c41af8011059a17ac51b8bd7008e28245178a2d146628c401880228023003c2c58001081a0dec001802b1b8201c41af809301ae021c01d847f1a2e30840088c5e810f102c17f802d010e30841a2837306f618043c88b2e810f28ac51a89ee80e3000c1af802b1b820004205837b0006018c06480d700e211442e6847f005a09ac0434071801e162c000840d0816101c001802b012601c461183450336036c01d81411a2d036e0158dc10486024206bc00309da018a068c05502b103262c5850f0002102c206837306f6000c4e5827900560b3451b8bd7008e13240e88354817f1504018822b078619542084047801e00ec2748093113e345c6118186803b003c04983c7003a04844218047017e09c41368a08817f1adc4e8401d8e360b641e382d305aa007205dc6e508a902be11d82aa81131b441658ae715de002c170887915a5011e4eb8a0704ee286a00ecad3001309b453240018012036c1bd80cf000600ac06086df00c602fc05786350d0a144405d86ad06621b441b9801d0002037402380890b0d011e023844d0ca209ec55e8ab3061a2ab205dc0cf063a02bc0b0802b000632c406d837b00c60de40e28b30815f032401680bf0666002406d837b019e000c01580c10dbe02ec031835f01a21ab40be80890e56031c023844d015e0d0c1a0833c81a304ac18e864f0f1a0382064c00901b60dec06780030056030436f806301920d7c18e80010f1a0d0c1bc80d116820b745a840bf86f202fa064c46b09521ab2057c0c90b2a02bc22d86d2819309bc13a8556817f000c060802b01b60dec03184030d5a000c1bd802b0182100c0fb84b713f2002406d80cf00c6000414080d70191002600480be81c32bcc13d8a6c8013003c1bd80db0182000c01585510dfa354401b800902ea024c005867300c61ab40678309063a0de405d83f506e6053c35188a90a7617ac125829f1bee1c2405e40db86f602ec1bc80db169d0376001852f053e) (q (ReplayFast.packedGroup 6 0xb400288a9000e1fbc45380030f9e0202001c005000222a400387ef005a229c004831f10d20ca40158c8d10ba053c26b8499089e178439884ef00060dbc1a380f904a61a943548889191e1a643198199036612e41d585b1001601740b2812500da003c448801b09e2004c44e81ef01d600ba005c79d0e6201dc006800b1122332c2268da50895002e1ed848f18c600e41cb801c80130ca401587ef191a21740a784d709321784398836f068e1e7407c84fb04a61864448888900ba017c0cc81b310d2160403b800d07b10006003800901020014000885d1152229c00b87ef057e22240cc84db000617cc25089410f821a9c35485c51bc21b7431986031a5e167c26a8465113100060038005115217841b4800b0fde00043ce88a70be6136c667862f036a1e5424f80f5113a033461888908017001400f80068013001445480070006002442e8329004614ec3f74009800a22a400380170fde128445384db006a129c2ed88a7002e1fbc25084f900561cc4001836d033225043548347036618cc3ce804910d2009c24985e30bca007469b8021064a07c406f80111abe2902002c00709ba01540018025012200140c58009001621346fe86a718e236cc4de812519e2267a005c53b1a32212a004c005004a002c0484005800e00140048007000a23dc2f08743004a024401580550006035468686a50d4e236c6478c710052049409f81370342354c67c8cfb015602c418c88b90c0e18143d488e50bb6129c1b085b10746005404a82b1003100a600380d50d4e0014012809100aa000c67888e5100a23d2012c007000a00940148c0b0ffd0096012800700aa000c02d80311376213400084a90fbe0e7c0568c71133e1a9c2b58a69132500c602d818b09ba000c69c8d190c6e212c4a180010fb9009600381250c520014012800980121ffa012c0070006016c177803706d20004426401384d2004a011c26900fd000e0018062803709a4082401184d231a2003c8a102b200c40018063136a01444778007033221146f0814f0fae02ac4db8011135218c4094849d02c6118418c831f0c4e017403085c5124618ec0cf898e8023000c4da805111de018c0a98031033237843eb801b133600440d984f90eea114427485db19e20e8c253846f027e008c40880270d820092018c00300c626d44c0835f0bea00c447783631aaa1a7c021864304da0efa018c98100620d944db4031800626d41af89810022018c2738b5303921f5c3de86370d8626da008c36f11de0dac0264009805206b40018063000200cc005800901220494008803d006e1e744548031114e06d426d8df3113a08a4317849f0b3603d402b8890806f05440c581b11b660da431b8c7113761f7c62386a70ce2361c0d78615133e269c0668c31132500ce19a8003035a0104048807b014d00260148335095e002c01e803301260022019c0010006018c26184c709a608e4124803306f6098a019c00300c6004c01f807880230044450400b866a000c020400980520cd40018063095e00cc004800b06ee1eb40be80130b9e00dc02881ff10ca00ec016400b8066002401483350006018c009800b050a09e41a8834b0312066c165807f005a013c0294013948237342c78d2b0ae20c2c048400b8066002419a80030052002c009804180fe00f601680510077015424c84d71c1222a2009c4af066a060c24985cf0012023c000800300521b7c0fc80130bd631346fa824b19ca201c150829f082a08e402780468027000c01d806280170cd41bf800300c612bc0b7800b0bce004c36f803b88d6012a009c3350006018c03f802d008a18ac50c86c08017000c11e8037066a12bc2e7800b03fe07ec179807300260d3a004c335000612bc015800906f61eb40be80a5006e06ea019c3350002000c03184af005200cc015800906f60dcc10987ad02fa12343448cfd115e026c02786828067000400180c7066a018c257802900760ddc02082f9006600f40168183091212340278b9b18420624029cc9d00a322844db8d191369013e0d6803106d201544db40418bbe030c009809b06a100ee00180010bbe1af419a817d00660102014c04f000e23dc02780070006018c00087a9015623bc02a84a90e8623d42f9867111ca0be40148125026a192c21f843711c2239c01d8c30805313a4656856b0b8a025c4704007800a1dd404f81c7000e00a2027c85d002e2282025c0450059011e1db84490166305a022c33b046a09ec5838c1b08b63072007c00f00c90106007804a8077003c40d402f801e022a014c00f0081009e007804e8047003c23a4021801e210a00ec00f196900660078596802b003c5124013801e317a006c00f0ba90006007800d0662072c0018063002a11cc1bf808301b231e42578d2d00d2055400e800100f6170c0358095138e00840098113013a111c00c842a8003003419881cb0006018c00a847306fe007400088a5110e225c4518d0518fa203a00ec00f001a020c0e58d2d02aa0cc4257806918f2007422f85c3138d000600681cb0002008c03580908047003404181cb1a5a055444a800f005a126400681cb000200545fc808318f20244454885d1112170c2f08050802b00040068331019e1fea000c00f05a2003419881cb002a020c395800318f2018c011800100120d7c069802701ba117c0aa8d2c804f) (ReplayFast.packedGroup 0 0x38005115200040168003002e367442e40038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19650 : (runProg 6 (evenMask 217) (s19650,get4 s19650 0) p19650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h64 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s19650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4935 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z6276 u16 16),Z936,Z936⟩,⟨Z1982,(R Z7680 u88 88),Z1982,Z1982⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z182,(R (R Z5125 u78 78) u126 126),Z182,Z182⟩,⟨Z1126,Z6933,Z1126,Z1126⟩,(R u107 Z2228 107),Z3637⟩,⟨⟨Z384,(R Z5347 u112 112),Z384,Z384⟩,⟨Z1353,(R Z7248 u30 30),Z1353,Z1353⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z614,(R (R (R Z5743 u56 56) u112 112) u120 120),Z614,Z614⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7430 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 Z2674 124),(R (R (R Z4714 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4985,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z6424,Z999,Z999⟩,Z2018,Z3372⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R Z6972 u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2249 43),Z3737⟩,⟨⟨(R u65 Z449 65),(R Z5407 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z7322 u16 16),Z1427,Z1427⟩,(R u113 Z2516 113),(R Z4124 u78 78)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5843 u56 56) u112 112) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1778,Z7464,Z1778,Z1778⟩,(R Z2757 u56 56),Z4768⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5045 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z6640,Z1030,Z1030⟩,Z2076,Z3460⟩,⟨⟨Z292,Z5211,Z292,Z292⟩,⟨Z1286,(R Z7055 u16 16),Z1286,Z1286⟩,(R u109 Z2315 109),Z3810⟩,⟨⟨(R Z506 u78 78),(R (R Z5490 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1494,(R Z7343 u16 16),Z1494,Z1494⟩,(R u49 Z2532 49),(R (R Z4237 u56 56) u120 120)⟩,⟨⟨Z775,Z5960,Z775,Z775⟩,⟨Z1841,(R Z7570 u88 88),Z1841,Z1841⟩,(R u113 Z2937 113),(R Z4833 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z5072 u78 78) u127 127),Z159,Z159⟩,⟨Z1077,(R Z6850 u30 30),Z1077,Z1077⟩,Z2178,Z3528⟩,⟨⟨Z341,(R (R Z5281 u56 56) u120 120),Z341,Z341⟩,⟨Z1322,Z7200,Z1322,Z1322⟩,(R u45 Z2336 45),Z3876⟩,⟨⟨Z565,(R (R Z5634 u56 56) u120 120),Z565,Z565⟩,⟨Z1572,(R Z7393 u16 16),Z1572,Z1572⟩,(R u113 Z2604 113),(R Z4546 u126 126)⟩,⟨⟨Z904,(R Z6108 u16 16),Z904,Z904⟩,⟨Z1913,(R Z7637 u88 88),Z1913,Z1913⟩,(R u43 (R u27 Z3018 27) 43),(R Z4904 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4947 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z981 87),(R Z6304 u88 88),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1987,(R Z7703 u30 30),Z1987,Z1987⟩,(R Z3236 u64 64)⟩,⟨⟨Z187,(R (R (R Z5144 u56 56) u78 78) u120 120),Z187,Z187⟩,⟨Z1130,(R Z6937 u30 30),Z1130,Z1130⟩,(R u107 Z2234 107),Z3654⟩,⟨⟨Z394,(R (R Z5369 u56 56) u120 120),Z394,Z394⟩,⟨Z1357,(R Z7263 u30 30),Z1357,Z1357⟩,(R u49 Z2496 49),(R Z4052 u78 78)⟩,⟨⟨Z618,(R (R (R Z5749 u56 56) u120 120) u127 127),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7436,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2708 113),(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5003,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R Z6460 u30 30) u88 88),Z1003,Z1003⟩,Z2047,Z3417⟩,⟨⟨Z249,(R (R (R (R Z5189 u56 56) u78 78) u120 120) u127 127),Z249,Z249⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6980 u88 88),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u107 Z2272 107),Z3760⟩,⟨⟨Z472,(R (R (R Z5413 u56 56) u120 120) u126 126),Z472,Z472⟩,⟨(R u124 (R u96 Z1452 96) 124),(R Z7327 u16 16),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,(R u113 Z2520 113),(R Z4148 u78 78)⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5853 u56 56) u112 112) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1782,(R Z7492 u30 30),Z1782,Z1782⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5050 u112 112) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),(R Z6755 u30 30),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2099 u112 112) u120 120),Z3465⟩,⟨⟨(R Z298 u78 78),(R (R Z5218 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1302 u91 91),(R Z7175 u16 16),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u109 Z2321 109),Z3830⟩,⟨⟨(R Z511 u78 78),(R (R Z5495 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1501,(R (R Z7353 u16 16) u30 30),Z1501,Z1501⟩,(R u113 Z2552 113),(R Z4252 u127 127)⟩,⟨⟨(R u96 Z811 96),(R Z5984 u88 88),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1859,Z7578,Z1859,Z1859⟩,Z2963,(R Z4857 u126 126)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5084 u56 56) u78 78) u120 120),Z165,Z165⟩,⟨Z1095,(R Z6905 u88 88),Z1095,Z1095⟩,Z2204,Z3572⟩,⟨⟨(R u87 Z345 87),(R Z5298 u112 112),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1336,(R Z7218 u30 30),Z1336,Z1336⟩,(R u109 Z2360 109),Z3881⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5643 u56 56) u112 112) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1591 27),(R Z7411 u88 88),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2616 113),(R Z4616 u126 126)⟩,⟨⟨Z920,Z6156,Z920,Z920⟩,⟨(R u109 Z1931 109),(R Z7646 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u124 Z3083 124) 128),(R Z4913 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4959,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z6332,Z991,Z991⟩,⟨Z1991,(R Z7736 u30 30),Z1991,Z1991⟩,Z3324⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z6959 u88 88),Z1140,Z1140⟩,(R u107 Z2239 107),Z3684⟩,⟨⟨(R Z403 u88 88),(R (R Z5393 u56 56) u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1366 27),(R Z7297 u16 16),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u113 Z2508 113),(R Z4104 u112 112)⟩,⟨⟨(R u45 Z628 45),(R (R Z5809 u112 112) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1755,Z7445,Z1755,Z1755⟩,(R u113 Z2718 113),(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5010 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,(R Z6476 u88 88),Z1007,Z1007⟩,Z2053,Z3433⟩,⟨⟨Z267,Z5200,Z267,Z267⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6992 u30 30),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u45 Z2299 45),Z3769⟩,⟨⟨Z483,(R Z5459 u112 112),Z483,Z483⟩,⟨(R u96 Z1456 96),(R (R Z7333 u16 16) u88 88),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u49 Z2524 49),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5859 u56 56) u120 120) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1802 43),Z7526,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2787,(R Z4797 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5057 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1050,(R Z6794 u88 88),Z1050,Z1050⟩,(R u109 (R u107 Z2129 107) 109),Z3493⟩,⟨⟨Z328,(R Z5242 u112 112),Z328,Z328⟩,⟨Z1307,(R Z7184 u16 16),Z1307,Z1307⟩,(R u109 Z2326 109),Z3849⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5502 u112 112) u127 127),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1516,(R Z7360 u16 16),Z1516,Z1516⟩,(R u113 Z2557 113),(R Z4450 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6036,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,Z7595,Z1876,Z1876⟩,Z2971,(R (R Z4879 u56 56) u120 120)⟩⟩,⟨⟨⟨Z173,(R Z5093 u78 78),Z173,Z173⟩,⟨Z1101,Z6913,Z1101,Z1101⟩,(R u43 Z2212 43),Z3579⟩,⟨⟨Z354,(R (R Z5305 u112 112) u126 126),Z354,Z354⟩,⟨Z1341,(R Z7227 u88 88),Z1341,Z1341⟩,(R u45 (R u43 Z2393 43) 45),Z3886⟩,⟨⟨Z597,(R (R (R Z5649 u56 56) u120 120) u127 127),Z597,Z597⟩,⟨(R u87 Z1612 87),Z7415,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2650 u56 56) u60 60),(R Z4692 u127 127)⟩,⟨⟨Z924,Z6220,Z924,Z924⟩,⟨Z1953,(R (R Z7652 u30 30) u88 88),Z1953,Z1953⟩,(R u124 Z3102 124),(R (R Z4919 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4964 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,(R Z6368 u30 30),Z995,Z995⟩,⟨Z2002,(R Z7772 u30 30),Z2002,Z2002⟩,Z3339⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u88 88),Z6964,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2243 43),Z3716⟩,⟨⟨(R u65 Z434 65),(R Z5401 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z7307 u16 16),Z1413,Z1413⟩,(R u113 Z2512 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u109 Z660 109),(R (R Z5824 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1771,Z7451,Z1771,Z1771⟩,Z2731,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5032 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z6552,Z1018,Z1018⟩,Z2060,Z3452⟩,⟨⟨Z283,(R (R Z5204 u56 56) u120 120),Z283,Z283⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z7005 u30 30),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u45 Z2310 45),Z3794⟩,⟨⟨Z499,(R Z5476 u112 112),Z499,Z499⟩,⟨Z1466,(R (R Z7337 u16 16) u88 88),Z1466,Z1466⟩,(R u49 Z2528 49),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨Z755,(R (R (R Z5868 u112 112) u126 126) u127 127),Z755,Z755⟩,⟨(R u107 Z1818 107),Z7558,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2834 u120 120) u127 127),(R Z4808 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5064 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1070 87),(R (R Z6820 u30 30) u88 88),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2155,Z3506⟩,⟨⟨(R u87 Z334 87),(R Z5263 u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1315,Z7192,Z1315,Z1315⟩,(R u45 Z2331 45),Z3868⟩,⟨⟨(R u107 Z547 107),(R Z5607 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 Z1547 96),(R (R Z7368 u16 16) u30 30),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2587 49),(R Z4534 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6068 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,Z7625,Z1887,Z1887⟩,(R u124 Z2987 124),(R (R Z4896 u112 112) u126 126)⟩⟩,⟨⟨⟨Z178,(R (R Z5101 u78 78) u127 127),Z178,Z178⟩,⟨Z1108,(R (R Z6920 u16 16) u88 88),Z1108,Z1108⟩,(R u43 Z2224 43),Z3595⟩,⟨⟨(R Z375 u16 16),(R (R Z5312 u126 126) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1347,Z7238,Z1347,Z1347⟩,(R u109 (R u107 Z2421 107) 109),Z3998⟩,⟨⟨Z608,(R Z5723 u126 126),Z608,Z608⟩,⟨(R u128 (R u96 Z1664 96) 128),(R Z7424 u88 88),(R u128 (R u96 Z1664 96) 128),(R u128 (R u96 Z1664 96) 128)⟩,(R (R Z2654 u56 56) u60 60),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨Z931,(R Z6244 u16 16),Z931,Z931⟩,⟨Z1965,(R (R Z7658 u30 30) u88 88),Z1965,Z1965⟩,(R u109 Z3150 109),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4936 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u23 23),(R Z6284 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1983,(R Z7688 u30 30),Z1983,Z1983⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z184,(R (R Z5126 u78 78) u127 127),Z184,Z184⟩,⟨Z1127,(R Z6934 u88 88),Z1127,Z1127⟩,(R u107 Z2229 107),Z3639⟩,⟨⟨Z386,(R (R Z5348 u56 56) u120 120),Z386,Z386⟩,⟨Z1354,Z7253,Z1354,Z1354⟩,(R (R Z2460 u16 16) u64 64),(R Z4042 u126 126)⟩,⟨⟨Z615,(R (R Z5745 u112 112) u126 126),Z615,Z615⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7432 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2677 u120 120),(R (R (R Z4716 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4986 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z6444,Z1000,Z1000⟩,Z2043,Z3378⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5185 u78 78) u112 112) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),(R (R Z6973 u30 30) u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2251 43),Z3756⟩,⟨⟨Z455,(R (R (R Z5408 u56 56) u112 112) u120 120),Z455,Z455⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z7323 u16 16) u30 30),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,(R u113 Z2517 113),(R Z4138 u78 78)⟩,⟨⟨(R Z693 u16 16),(R (R Z5845 u112 112) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1779,Z7466,Z1779,Z1779⟩,Z2770,Z4769⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5046 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z6676,Z1031,Z1031⟩,Z2079,Z3462⟩,⟨⟨(R Z294 u78 78),Z5215,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1287,(R (R Z7056 u16 16) u88 88),Z1287,Z1287⟩,(R u109 Z2316 109),Z3811⟩,⟨⟨(R Z507 u78 78),(R Z5492 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1497,(R (R Z7344 u16 16) u30 30),Z1497,Z1497⟩,(R u113 Z2549 113),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z776,(R Z5968 u16 16),Z776,Z776⟩,⟨Z1849,(R Z7571 u88 88),Z1849,Z1849⟩,Z2942,(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R Z5077 u78 78),Z160,Z160⟩,⟨(R u87 Z1082 87),(R Z6851 u30 30),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2201,Z3545⟩,⟨⟨(R u87 Z342 87),(R Z5283 u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1323,(R Z7215 u88 88),Z1323,Z1323⟩,(R u45 Z2337 45),Z3878⟩,⟨⟨Z579,(R (R Z5639 u56 56) u120 120),Z579,Z579⟩,⟨(R u27 Z1584 27),(R Z7399 u88 88),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2605 113),Z4600⟩,⟨⟨Z905,(R Z6124 u88 88),Z905,Z905⟩,⟨(R u109 Z1918 109),(R Z7639 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u124 (R u107 Z3028 107) 124),(R Z4905 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4948 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),Z6312,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1988,Z7728,Z1988,Z1988⟩,Z3237⟩,⟨⟨Z188,(R (R Z5146 u78 78) u126 126),Z188,Z188⟩,⟨Z1131,Z6942,Z1131,Z1131⟩,(R u107 Z2236 107),Z3665⟩,⟨⟨Z397,(R Z5371 u126 126),Z397,Z397⟩,⟨Z1359,(R Z7294 u16 16),Z1359,Z1359⟩,(R u49 Z2505 49),Z4056⟩,⟨⟨(R u45 Z622 45),(R (R Z5792 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7440,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2712 113),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5004,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z6466 u88 88),Z1004,Z1004⟩,Z2048,Z3418⟩,⟨⟨Z261,(R (R (R Z5192 u78 78) u126 126) u127 127),Z261,Z261⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6983 u30 30),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u124 (R u107 Z2276 107) 124),Z3762⟩,⟨⟨Z475,(R (R (R Z5414 u56 56) u120 120) u127 127),Z475,Z475⟩,⟨Z1453,(R Z7328 u16 16),Z1453,Z1453⟩,(R u113 Z2521 113),(R Z4156 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5855 u112 112) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1784,(R Z7502 u88 88),Z1784,Z1784⟩,(R Z2783 u120 120),Z4791⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),(R Z6766 u16 16),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R Z2100 u112 112) u120 120),Z3467⟩,⟨⟨(R Z299 u78 78),(R Z5220 u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1304 u91 91),(R (R Z7176 u16 16) u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2323 109),Z3843⟩,⟨⟨Z512,(R Z5498 u127 127),Z512,Z512⟩,⟨Z1513,(R Z7354 u16 16),Z1513,Z1513⟩,(R u113 Z2553 113),(R (R Z4300 u56 56) u120 120)⟩,⟨⟨(R u96 Z820 96),Z5992,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1866,Z7586,Z1866,Z1866⟩,Z2965,(R Z4858 u127 127)⟩⟩,⟨⟨⟨Z166,(R (R Z5086 u78 78) u126 126),Z166,Z166⟩,⟨Z1096,Z6906,Z1096,Z1096⟩,Z2205,Z3574⟩,⟨⟨(R u87 Z346 87),(R (R Z5299 u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1337,Z7220,Z1337,Z1337⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3882⟩,⟨⟨Z592,(R (R Z5645 u112 112) u126 126),Z592,Z592⟩,⟨(R u96 (R u87 Z1600 87) 96),Z7412,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,(R u113 Z2617 113),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨Z921,Z6174,Z921,Z921⟩,⟨Z1943,(R Z7647 u88 88),Z1943,Z1943⟩,(R u128 (R u124 Z3089 124) 128),(R Z4915 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4960,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z6342,Z992,Z992⟩,⟨Z1992,(R Z7737 u30 30),Z1992,Z1992⟩,Z3325⟩,⟨⟨(R u1 Z200 1),(R (R Z5164 u78 78) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1142 u88 88),Z6960,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2240 107),Z3708⟩,⟨⟨(R Z404 u88 88),(R Z5396 u127 127),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1383 27),(R (R Z7298 u16 16) u30 30),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u113 Z2509 113),(R (R Z4105 u56 56) u120 120)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5813 u56 56) u120 120) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1756,Z7446,Z1756,Z1756⟩,(R u113 Z2719 113),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5011 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z6484 u88 88),Z1008,Z1008⟩,Z2054,Z3434⟩,⟨⟨Z270,Z5201,Z270,Z270⟩,⟨Z1213,Z6995,Z1213,Z1213⟩,(R u45 Z2300 45),Z3773⟩,⟨⟨Z488,(R (R Z5460 u56 56) u120 120),Z488,Z488⟩,⟨(R u124 (R u96 Z1457 96) 124),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,(R u49 Z2525 49),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z748 u16 16),(R (R Z5862 u126 126) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1804 43),Z7527,(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2801,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5058 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,Z6796,Z1051,Z1051⟩,(R u109 (R u107 Z2139 107) 109),Z3495⟩,⟨⟨(R u87 Z329 87),(R (R Z5243 u56 56) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1309,Z7189,Z1309,Z1309⟩,(R u109 Z2327 109),Z3854⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R (R Z5504 u56 56) u120 120) u126 126),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1517,(R (R Z7362 u16 16) u30 30),Z1517,Z1517⟩,(R u113 Z2558 113),(R Z4452 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6040 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z7601 u30 30),Z1877,Z1877⟩,(R u124 Z2975 124),(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z5095 u78 78),Z175,Z175⟩,⟨Z1102,Z6915,Z1102,Z1102⟩,(R u43 Z2213 43),Z3585⟩,⟨⟨Z356,(R (R Z5306 u112 112) u127 127),Z356,Z356⟩,⟨Z1342,(R Z7228 u88 88),Z1342,Z1342⟩,(R u45 (R u43 Z2394 43) 45),Z3976⟩,⟨⟨Z602,(R (R Z5652 u126 126) u127 127),Z602,Z602⟩,⟨(R u128 (R u96 Z1655 96) 128),Z7419,(R u128 (R u96 Z1655 96) 128),(R u128 (R u96 Z1655 96) 128)⟩,(R Z2651 u56 56),(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨⟨Z926,(R Z6236 u16 16),Z926,Z926⟩,⟨Z1955,(R (R Z7653 u30 30) u88 88),Z1955,Z1955⟩,(R u45 Z3108 45),(R (R Z4920 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4965 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,(R Z6404 u88 88),Z996,Z996⟩,⟨Z2006,(R Z7778 u30 30),Z2006,Z2006⟩,Z3351⟩,⟨⟨(R u65 Z226 65),(R (R Z5173 u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z6967,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2244 43),Z3719⟩,⟨⟨(R u65 Z437 65),(R Z5402 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1415 27),(R (R Z7308 u16 16) u88 88),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u113 Z2513 113),(R Z4116 u126 126)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5828 u56 56) u112 112) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1772,(R Z7453 u30 30),Z1772,Z1772⟩,Z2734,(R (R Z4763 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5035 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R Z6572 u30 30),Z1019,Z1019⟩,Z2062,Z3454⟩,⟨⟨Z285,(R Z5206 u126 126),Z285,Z285⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),(R Z7007 u30 30),(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,(R u45 Z2311 45),Z3797⟩,⟨⟨Z500,(R (R Z5477 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1489 u30 30),(R (R Z7338 u16 16) u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2529 49),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨Z772,(R (R (R (R Z5871 u56 56) u120 120) u126 126) u127 127),Z772,Z772⟩,⟨(R u107 Z1819 107),(R Z7567 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2902 49),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z5068 u78 78) u112 112),Z139,Z139⟩,⟨(R u87 Z1071 87),(R Z6824 u88 88),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2175,Z3517⟩,⟨⟨Z335,(R (R Z5264 u56 56) u120 120),Z335,Z335⟩,⟨Z1316,(R Z7193 u30 30),Z1316,Z1316⟩,(R u45 Z2332 45),Z3873⟩,⟨⟨(R u107 Z551 107),(R (R Z5621 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1550,(R Z7371 u16 16),Z1550,Z1550⟩,(R u49 Z2588 49),(R Z4536 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6076,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z7628,Z1888,Z1888⟩,(R u124 Z2988 124),(R (R Z4897 u112 112) u127 127)⟩⟩,⟨⟨⟨Z179,(R Z5116 u78 78),Z179,Z179⟩,⟨Z1111,(R Z6922 u16 16),Z1111,Z1111⟩,(R u43 Z2225 43),Z3613⟩,⟨⟨(R Z379 u16 16),(R (R Z5323 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1348,Z7240,Z1348,Z1348⟩,(R Z2456 u64 64),Z4006⟩,⟨⟨Z609,(R (R Z5728 u56 56) u120 120),Z609,Z609⟩,⟨(R u128 (R u96 Z1667 96) 128),(R (R Z7425 u30 30) u88 88),(R u128 (R u96 Z1667 96) 128),(R u128 (R u96 Z1667 96) 128)⟩,(R u124 Z2662 124),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z932,(R (R Z6248 u16 16) u88 88),Z932,Z932⟩,⟨Z1967,(R Z7663 u88 88),Z1967,Z1967⟩,(R u109 Z3151 109),Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4939,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z968 87),Z6296,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1984,Z7693,Z1984,Z1984⟩,(R Z3232 u64 64)⟩,⟨⟨Z185,(R Z5139 u78 78),Z185,Z185⟩,⟨Z1128,Z6935,Z1128,Z1128⟩,(R u107 Z2230 107),Z3641⟩,⟨⟨Z390,Z5366,Z390,Z390⟩,⟨Z1355,Z7255,Z1355,Z1355⟩,(R u49 Z2490 49),(R Z4046 u127 127)⟩,⟨⟨Z616,(R (R Z5746 u112 112) u127 127),Z616,Z616⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7434,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2682 49),(R (R (R Z4718 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4987 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R Z6456 u88 88),Z1001,Z1001⟩,Z2044,Z3395⟩,⟨⟨Z244,(R (R (R Z5186 u78 78) u112 112) u127 127),Z244,Z244⟩,⟨(R u87 Z1189 87),(R Z6975 u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2270 107),Z3758⟩,⟨⟨Z459,(R (R Z5410 u112 112) u126 126),Z459,Z459⟩,⟨(R u96 Z1450 96),(R Z7325 u16 16),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2518 113),(R Z4140 u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5848 u56 56) u120 120) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1780,Z7472,Z1780,Z1780⟩,Z2779,Z4773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5047 u56 56) u112 112) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z6696,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2088,Z3463⟩,⟨⟨(R Z295 u78 78),Z5216,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1299,Z7090,Z1299,Z1299⟩,(R u109 Z2317 109),Z3813⟩,⟨⟨(R Z508 u78 78),(R Z5493 u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1498,(R Z7347 u16 16),Z1498,Z1498⟩,(R u113 Z2550 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z808,Z5972,Z808,Z808⟩,⟨Z1853,(R Z7574 u88 88),Z1853,Z1853⟩,Z2946,(R Z4854 u112 112)⟩⟩,⟨⟨⟨Z161,(R Z5081 u78 78),Z161,Z161⟩,⟨(R u87 Z1083 87),Z6902,(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2202,Z3546⟩,⟨⟨(R u87 Z343 87),(R (R Z5288 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1327,Z7216,Z1327,Z1327⟩,(R u45 Z2338 45),Z3879⟩,⟨⟨(R Z587 u16 16),(R Z5641 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1585 27),Z7401,(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2613 113),(R (R Z4606 u56 56) u120 120)⟩,⟨⟨Z906,(R Z6136 u30 30),Z906,Z906⟩,⟨(R u109 Z1924 109),(R Z7641 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u124 (R u107 Z3033 107) 124),(R Z4908 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4951 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z6316 u30 30),Z989,Z989⟩,⟨Z1989,(R Z7733 u30 30),Z1989,Z1989⟩,Z3321⟩,⟨⟨Z189,(R (R Z5147 u78 78) u127 127),Z189,Z189⟩,⟨Z1138,Z6944,Z1138,Z1138⟩,(R u107 Z2237 107),Z3672⟩,⟨⟨(R Z400 u88 88),(R Z5372 u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1361 27),(R (R Z7295 u16 16) u88 88),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u113 Z2506 113),Z4072⟩,⟨⟨(R u45 Z625 45),(R (R Z5798 u56 56) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,Z7442,Z1731,Z1731⟩,(R u113 Z2713 113),Z4736⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5007 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z6468 u88 88),Z1005,Z1005⟩,Z2049,Z3420⟩,⟨⟨Z262,Z5197,Z262,Z262⟩,⟨(R (R u87 Z1197 87) u88 88),Z6986,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2277 107),Z3763⟩,⟨⟨Z477,(R Z5438 u112 112),Z477,Z477⟩,⟨(R u124 Z1454 124),(R Z7330 u16 16),(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2522,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z724,(R (R Z5856 u112 112) u127 127),Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z7503 u30 30) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2784 u120 120) u126 126),Z4792⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5053 u56 56) u120 120) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R (R Z6767 u16 16) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2101 u112 112) u120 120),Z3489⟩,⟨⟨Z300,(R Z5221 u127 127),Z300,Z300⟩,⟨Z1305,(R Z7178 u16 16),Z1305,Z1305⟩,(R u109 Z2324 109),Z3847⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1514,(R Z7356 u16 16),Z1514,Z1514⟩,(R u113 Z2554 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z5996 u30 30),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1873,Z7590,Z1873,Z1873⟩,(R Z2968 u60 60),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨Z167,(R (R Z5087 u78 78) u127 127),Z167,Z167⟩,⟨Z1098,Z6907,Z1098,Z1098⟩,Z2206,Z3575⟩,⟨⟨Z348,(R Z5302 u127 127),Z348,Z348⟩,⟨Z1338,Z7222,Z1338,Z1338⟩,Z2382,Z3883⟩,⟨⟨Z593,(R (R Z5646 u112 112) u127 127),Z593,Z593⟩,⟨(R u96 Z1601 96),Z7413,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2626,(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z922,Z6184,Z922,Z922⟩,⟨Z1946,(R Z7648 u88 88),Z1946,Z1946⟩,(R u128 (R u124 Z3091 124) 128),(R (R Z4916 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4961 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z6356 u88 88),Z993,Z993⟩,⟨Z1994,(R Z7739 u30 30),Z1994,Z1994⟩,Z3326⟩,⟨⟨(R u1 Z206 1),(R Z5166 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u88 88),Z6961,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u107 Z2241 107),Z3710⟩,⟨⟨(R Z405 u88 88),(R Z5398 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1384 27),(R Z7303 u16 16),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u113 Z2510 113),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R u109 Z657 109),(R (R Z5816 u126 126) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z7448,Z1768,Z1768⟩,(R u113 Z2720 113),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5025 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z6486 u88 88),Z1009,Z1009⟩,Z2056,Z3439⟩,⟨⟨Z276,Z5202,Z276,Z276⟩,⟨(R (R Z1222 u23 23) u32 32),Z6997,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,(R u45 Z2301 45),Z3774⟩,⟨⟨Z489,(R Z5463 u127 127),Z489,Z489⟩,⟨(R u124 (R u96 Z1458 96) 124),(R (R Z7335 u16 16) u88 88),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,(R u49 Z2526 49),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5864 u56 56) u112 112) u120 120) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1807,Z7547,Z1807,Z1807⟩,Z2804,Z4804⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5060 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1065 u23 23),Z6801,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3496⟩,⟨⟨Z331,(R Z5245 u126 126),Z331,Z331⟩,⟨Z1310,(R Z7190 u88 88),Z1310,Z1310⟩,(R u109 Z2328 109),Z3861⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5505 u56 56) u120 120) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,(R (R Z7364 u16 16) u30 30),Z1518,Z1518⟩,(R u49 Z2576 49),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6044,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,Z7608,Z1879,Z1879⟩,(R u124 Z2976 124),(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z5097 u78 78) u112 112),Z176,Z176⟩,⟨Z1105,(R Z6917 u16 16),Z1105,Z1105⟩,(R u43 Z2214 43),Z3589⟩,⟨⟨Z363,(R (R (R Z5308 u56 56) u120 120) u126 126),Z363,Z363⟩,⟨Z1343,(R (R Z7229 u30 30) u88 88),Z1343,Z1343⟩,(R u45 (R u43 Z2395 43) 45),(R Z3980 u78 78)⟩,⟨⟨Z606,(R Z5720 u112 112),Z606,Z606⟩,⟨(R u128 (R u96 Z1658 96) 128),Z7421,(R u128 (R u96 Z1658 96) 128),(R u128 (R u96 Z1658 96) 128)⟩,(R Z2652 u60 60),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨⟨Z927,(R Z6240 u16 16),Z927,Z927⟩,⟨Z1957,(R (R Z7655 u30 30) u88 88),Z1957,Z1957⟩,(R u45 Z3115 45),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R Z6414 u30 30),Z997,Z997⟩,⟨Z2009,(R Z7792 u30 30),Z2009,Z2009⟩,Z3357⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),Z6969,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2246 43),Z3733⟩,⟨⟨(R u65 Z440 65),(R (R Z5404 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1416 27),(R (R Z7320 u16 16) u88 88),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u113 Z2514 113),(R Z4120 u127 127)⟩,⟨⟨(R u109 Z664 109),(R (R Z5830 u112 112) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,(R Z7457 u30 30),Z1774,Z1774⟩,Z2752,(R (R (R Z4764 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5038 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z6584 u30 30),Z1025,Z1025⟩,Z2064,Z3456⟩,⟨⟨Z286,(R Z5207 u127 127),Z286,Z286⟩,⟨Z1254,Z7010,Z1254,Z1254⟩,(R u45 Z2312 45),Z3799⟩,⟨⟨Z501,(R (R Z5484 u56 56) u120 120),Z501,Z501⟩,⟨(R Z1490 u30 30),(R (R Z7339 u16 16) u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2530 49),Z4220⟩,⟨⟨Z773,Z5882,Z773,Z773⟩,⟨(R u107 Z1828 107),(R Z7568 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2928 113),(R Z4811 u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5069 u56 56) u78 78) u120 120),Z141,Z141⟩,⟨(R u87 Z1072 87),(R Z6839 u30 30),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2176,Z3519⟩,⟨⟨(R u87 Z336 87),(R Z5266 u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1317,Z7194,Z1317,Z1317⟩,(R u45 Z2333 45),Z3874⟩,⟨⟨(R u107 Z556 107),(R (R Z5628 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1556 96),(R Z7373 u16 16),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2602 113),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z883,Z6084,Z883,Z883⟩,⟨Z1890,(R Z7633 u88 88),Z1890,Z1890⟩,Z2992,(R (R (R Z4899 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨Z180,(R (R Z5122 u78 78) u112 112),Z180,Z180⟩,⟨Z1114,(R (R Z6923 u16 16) u30 30),Z1114,Z1114⟩,(R u107 Z2226 107),Z3620⟩,⟨⟨Z380,Z5344,Z380,Z380⟩,⟨Z1350,Z7244,Z1350,Z1350⟩,(R Z2457 u16 16),Z4020⟩,⟨⟨Z612,(R Z5733 u112 112),Z612,Z612⟩,⟨(R u128 (R u96 Z1670 96) 128),(R Z7426 u88 88),(R u128 (R u96 Z1670 96) 128),(R u128 (R u96 Z1670 96) 128)⟩,(R u124 Z2663 124),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨Z933,(R (R Z6260 u16 16) u30 30),Z933,Z933⟩,⟨Z1972,(R Z7669 u88 88),Z1972,Z1972⟩,(R (R Z3153 u126 126) u127 127),(R Z4932 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4943,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z969 87),Z6300,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1985,Z7695,Z1985,Z1985⟩,(R Z3234 u64 64)⟩,⟨⟨Z186,(R (R Z5143 u78 78) u112 112),Z186,Z186⟩,⟨Z1129,Z6936,Z1129,Z1129⟩,(R u107 Z2233 107),Z3642⟩,⟨⟨Z392,(R Z5368 u112 112),Z392,Z392⟩,⟨Z1356,(R Z7261 u30 30),Z1356,Z1356⟩,(R u49 Z2491 49),(R Z4048 u127 127)⟩,⟨⟨Z617,(R (R (R Z5748 u56 56) u120 120) u126 126),Z617,Z617⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7435 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2688 49),(R (R (R Z4720 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4990 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R (R Z6457 u30 30) u88 88),Z1002,Z1002⟩,Z2046,Z3399⟩,⟨⟨Z247,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z247,Z247⟩,⟨(R u87 Z1191 87),(R Z6978 u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u124 (R u107 Z2271 107) 124),Z3759⟩,⟨⟨Z471,(R (R Z5411 u112 112) u127 127),Z471,Z471⟩,⟨(R u96 Z1451 96),(R Z7326 u16 16),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2519 113),(R Z4146 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5849 u56 56) u120 120) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1781,Z7484,Z1781,Z1781⟩,(R (R Z2781 u120 120) u126 126),(R Z4779 u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z5049 u112 112) u126 126),Z87,Z87⟩,⟨(R Z1037 u88 88),(R Z6715 u16 16),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z2096 u112 112) u120 120),Z3464⟩,⟨⟨(R Z297 u78 78),(R Z5217 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1301 u91 91),(R Z7173 u16 16),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u109 Z2320 109),Z3823⟩,⟨⟨(R Z510 u78 78),(R Z5494 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1500,(R Z7349 u16 16),Z1500,Z1500⟩,(R u113 Z2551 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u96 Z809 96),Z5976,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1856,(R Z7576 u88 88),Z1856,Z1856⟩,Z2952,(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5083 u78 78) u112 112),Z164,Z164⟩,⟨Z1093,Z6904,Z1093,Z1093⟩,Z2203,Z3547⟩,⟨⟨Z344,(R (R Z5294 u56 56) u120 120),Z344,Z344⟩,⟨Z1335,Z7217,Z1335,Z1335⟩,(R u45 Z2339 45),Z3880⟩,⟨⟨(R Z588 u16 16),(R Z5642 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,Z7406,Z1588,Z1588⟩,(R u113 Z2614 113),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨Z907,Z6148,Z907,Z907⟩,⟨(R u109 Z1925 109),(R (R Z7643 u30 30) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u128 (R u124 Z3079 124) 128),(R Z4910 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4955,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z6322,Z990,Z990⟩,⟨Z1990,(R Z7735 u30 30),Z1990,Z1990⟩,Z3322⟩,⟨⟨Z190,(R (R Z5160 u78 78) u112 112),Z190,Z190⟩,⟨Z1139,Z6954,Z1139,Z1139⟩,(R u107 Z2238 107),Z3680⟩,⟨⟨(R Z402 u88 88),(R Z5392 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1362 27),(R Z7296 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u113 Z2507 113),Z4080⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1754,(R Z7444 u30 30),Z1754,Z1754⟩,(R u113 Z2714 113),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5008 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R Z6472 u88 88),Z1006,Z1006⟩,Z2051,Z3432⟩,⟨⟨Z263,Z5199,Z263,Z263⟩,⟨(R (R u87 Z1198 87) u88 88),Z6988,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u124 (R u107 Z2278 107) 124),Z3764⟩,⟨⟨Z478,Z5458,Z478,Z478⟩,⟨(R u124 Z1455 124),(R (R Z7332 u16 16) u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2523 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5858 u56 56) u120 120) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),(R Z7507 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R (R Z2786 u120 120) u126 126),(R Z4794 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5056 u126 126) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z6773 u16 16),Z1042,Z1042⟩,(R u45 (R u43 Z2103 43) 45),Z3491⟩,⟨⟨Z309,Z5236,Z309,Z309⟩,⟨(R Z1306 u91 91),(R (R Z7179 u16 16) u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2325 109),Z3848⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5501 u112 112) u126 126),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1515,(R Z7358 u16 16),Z1515,Z1515⟩,(R u113 Z2555 113),Z4436⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6016,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z7593,Z1875,Z1875⟩,(R Z2970 u60 60),(R Z4878 u112 112)⟩⟩,⟨⟨⟨Z172,(R Z5091 u78 78),Z172,Z172⟩,⟨Z1099,(R Z6908 u30 30),Z1099,Z1099⟩,(R u43 Z2210 43),Z3578⟩,⟨⟨Z353,(R (R (R Z5303 u56 56) u112 112) u120 120),Z353,Z353⟩,⟨Z1340,Z7225,Z1340,Z1340⟩,(R u45 (R u43 Z2383 43) 45),Z3885⟩,⟨⟨Z596,(R (R (R Z5648 u56 56) u120 120) u126 126),Z596,Z596⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z7414 u30 30),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨Z923,(R Z6186 u88 88),Z923,Z923⟩,⟨Z1947,(R Z7650 u88 88),Z1947,Z1947⟩,(R u128 (R u124 Z3095 124) 128),(R (R (R Z4917 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4962 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,Z6364,Z994,Z994⟩,⟨Z1995,(R Z7770 u30 30),Z1995,Z1995⟩,Z3328⟩,⟨⟨(R u65 Z221 65),(R (R Z5167 u78 78) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R Z6962 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2242,Z3713⟩,⟨⟨(R u1 Z414 1),(R (R Z5399 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1386 27),(R Z7305 u16 16),(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u113 Z2511 113),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R u109 Z659 109),(R (R Z5819 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,Z7449,Z1769,Z1769⟩,(R u113 Z2726 113),(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5028 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,(R Z6536 u30 30),Z1017,Z1017⟩,Z2058,Z3451⟩,⟨⟨Z277,(R Z5203 u112 112),Z277,Z277⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R Z7002 u30 30),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,(R u45 Z2308 45),Z3793⟩,⟨⟨Z495,Z5474,Z495,Z495⟩,⟨(R u124 Z1459 124),(R (R Z7336 u16 16) u88 88),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2527 49),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨Z750,(R (R (R (R Z5865 u56 56) u112 112) u120 120) u127 127),Z750,Z750⟩,⟨(R u107 Z1815 107),Z7557,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2829 87),Z4806⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5062 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1068 u23 23),(R Z6819 u88 88),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3498⟩,⟨⟨(R u87 Z332 87),(R Z5246 u127 127),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1311,Z7191,Z1311,Z1311⟩,(R u45 Z2330 45),Z3866⟩,⟨⟨(R u107 Z545 107),(R (R Z5604 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1546 96),(R (R Z7366 u16 16) u30 30),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2579 49),(R Z4468 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6052,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,Z7614,Z1885,Z1885⟩,(R u124 Z2986 124),(R (R (R Z4894 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z177,(R (R (R Z5098 u56 56) u78 78) u120 120),Z177,Z177⟩,⟨Z1107,(R Z6919 u16 16),Z1107,Z1107⟩,(R u43 Z2223 43),Z3591⟩,⟨⟨Z365,(R (R (R Z5309 u56 56) u120 120) u127 127),Z365,Z365⟩,⟨Z1344,(R Z7236 u88 88),Z1344,Z1344⟩,(R u109 (R u107 Z2419 107) 109),Z3984⟩,⟨⟨Z607,(R (R Z5721 u56 56) u120 120),Z607,Z607⟩,⟨(R u128 (R u96 Z1661 96) 128),(R Z7423 u88 88),(R u128 (R u96 Z1661 96) 128),(R u128 (R u96 Z1661 96) 128)⟩,(R (R Z2653 u56 56) u60 60),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨Z930,(R Z6242 u16 16),Z930,Z930⟩,⟨Z1962,(R (R Z7656 u30 30) u88 88),Z1962,Z1962⟩,(R u45 Z3121 45),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4982,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R Z6416 u30 30),Z998,Z998⟩,Z2012,Z3359⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),(R Z6971 u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2247 43),Z3735⟩,⟨⟨(R u65 Z446 65),(R Z5406 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1421 27),(R Z7321 u16 16),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u113 Z2515 113),(R Z4122 u78 78)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5834 u56 56) u120 120) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,(R Z7459 u30 30),Z1775,Z1775⟩,Z2754,(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5043 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R Z6588 u30 30),Z1029,Z1029⟩,Z2067,Z3458⟩,⟨⟨Z289,Z5209,Z289,Z289⟩,⟨(R u27 Z1255 27),Z7023,(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u109 Z2313 109),Z3800⟩,⟨⟨Z505,(R Z5489 u112 112),Z505,Z505⟩,⟨(R Z1491 u30 30),(R (R Z7341 u16 16) u88 88),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u49 Z2531 49),(R Z4236 u112 112)⟩,⟨⟨Z774,Z5956,Z774,Z774⟩,⟨Z1837,(R (R Z7569 u30 30) u88 88),Z1837,Z1837⟩,(R u113 Z2934 113),(R Z4812 u127 127)⟩⟩,⟨⟨⟨Z158,(R (R Z5071 u78 78) u126 126),Z158,Z158⟩,⟨Z1076,Z6843,Z1076,Z1076⟩,Z2177,Z3521⟩,⟨⟨(R u87 Z340 87),(R Z5267 u127 127),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1321,Z7195,Z1321,Z1321⟩,(R u45 Z2335 45),Z3875⟩,⟨⟨(R Z559 u91 91),(R Z5631 u127 127),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z7384 u16 16),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u113 Z2603 113),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z894,Z6096,Z894,Z894⟩,⟨(R u45 Z1892 45),(R (R Z7634 u30 30) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2997 u126 126),(R (R (R Z4900 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨Z181,(R (R (R Z5123 u56 56) u78 78) u120 120),Z181,Z181⟩,⟨(R Z1116 u30 30),(R Z6928 u16 16),(R Z1116 u30 30),(R Z1116 u30 30)⟩,(R u107 Z2227 107),Z3633⟩,⟨⟨Z381,Z5346,Z381,Z381⟩,⟨Z1351,Z7246,Z1351,Z1351⟩,(R (R Z2458 u16 16) u64 64),(R Z4032 u112 112)⟩,⟨⟨Z613,(R (R Z5739 u56 56) u120 120),Z613,Z613⟩,⟨(R u96 (R Z1672 u88 88) 96),(R Z7429 u88 88),(R u96 (R Z1672 u88 88) 96),(R u96 (R Z1672 u88 88) 96)⟩,(R u124 Z2669 124),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨Z934,(R Z6272 u16 16),Z934,Z934⟩,⟨Z1979,(R Z7676 u88 88),Z1979,Z1979⟩,(R Z3179 u64 64),(R (R Z4933 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19650 ok19650)
