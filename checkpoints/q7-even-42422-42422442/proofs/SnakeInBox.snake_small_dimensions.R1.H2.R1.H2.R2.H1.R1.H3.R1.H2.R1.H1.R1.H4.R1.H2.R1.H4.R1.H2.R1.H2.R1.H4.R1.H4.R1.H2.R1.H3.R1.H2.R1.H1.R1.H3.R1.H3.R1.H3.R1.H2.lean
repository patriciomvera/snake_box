import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s35882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 9002776801278559600660) (lf 57349)) (node (lf 864779649745617040) (lf 6346391609265000529936) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 66524816023593) (lf 954855485616848936) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 950363986388828202) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3211625) (lf 1062946279820984368) (lf 84122371432583)) (node (lf 31339370061833) (lf 83565970948120) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592305) (lf 9372062976718496792620) (lf 4362592305) (lf 4362592305)) (node (lf 15638257863) (lf 8781316786604770230280) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 94568939094044) (lf 936838887815708708) (lf 44533509398543)) (node (lf 130304812884133) (lf 927828389891653660) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415693) (lf 9371900852629469298742) (lf 14027415693) (lf 14027415693)) (node (lf 893033) (lf 9002677717688710758412) (lf 893033) (lf 893033))) (node (node (lf 6715326495144419672198) (lf 107215269134388) (lf 8560226092389193351210) (lf 6715326495144419672198)) (node (lf 11289920812058490978322) (lf 774706000816341022) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1098997070630109332) (lf 1098994316951322636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 115457101795695841518534718) (lf 6272559595874242691086) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3211577) (lf 936830091722686484) (lf 1597587)) (node (lf 29140078338053) (lf 9371702673355143708688) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819194011) (lf 9371900844932887904296) (lf 12819194011) (lf 12819194011)) (node (lf 843877) (lf 1044957720908464176) (lf 843877) (lf 843877))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 1044938478381236284) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 6715371531134182948888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 1008911876090232878) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 7674593206973476683784) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114909770817679) (lf 774708756708950046) (lf 8707908128071660404772) (lf 114909770817679)) (node (lf 25841409253391) (lf 900814488306286620) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 9150593972437638709312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316468) (lf 6936714439023520940044) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 720660063086346376) (lf 954868685058244672) (lf 7010609521500759752752) (lf 720660063086346376)) (node (lf 64325524332597) (lf 1144001175226794014) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728711) (lf 1004406080929234964) (lf 1728711) (lf 1728711)) (node (lf 794689) (lf 6494019603950962294798) (lf 794689) (lf 794689)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 9003074038853966594068) (lf 13221568645)) (node (lf 30239321546759) (lf 1116971880478523408) (lf 30239321546759) (lf 30239321546759)) (node (lf 11658630518499183001628) (lf 927836086473228332) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1925283) (lf 134154579509304) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 107212047613968) (lf 6494001601647080685604) (lf 24740957888523)) (node (lf 26941055131661) (lf 1116976278525034520) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503843527) (lf 1008906378532012084) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 846751500763332616) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 1116999920575774750) (lf 1062940778772758566) (lf 3422724115)) (node (lf 35737416622121) (lf 123151745187868) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412305) (lf 9372063005305799114848) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130791) (lf 8560054939110678544396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164980977407000588) (lf 1144027568137027662) (lf 1098976173398360114) (lf 10478164980977407000588)) (node (lf 34638307680295) (lf 8265006123018195828766) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 1004393987374891044) (lf 8120967257) (lf 8120967257)) (node (lf 3440913) (lf 8781505941087655018510) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 1044926383753330726) (lf 11208351879)) (node (lf 26940786663461) (lf 7600923328666862616592) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575607) (lf 9150449846254446313516) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 6272523563778688778248) (lf 15906709733) (lf 15906709733))) (node (node (lf 113809185431691) (lf 89620398440472) (lf 6567833613938326896676) (lf 113809185431691)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1144027563506122804) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438094895) (lf 6051171644292049518604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116558232961156) (lf 1116987276527599660) (lf 801734195918815274) (lf 116558232961156)) (node (lf 106114751766697) (lf 954873077803057180) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322158224) (lf 950349690724188172) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933528) (lf 846753699786588172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014031999119) (lf 7822104113566684741648) (lf 1071984262045827128) (lf 105014031999119)) (node (lf 31339772813353) (lf 9372062969021915398174) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 1071979317867429924) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 6493992585651732906004) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 7674638249566820237332) (lf 1138821)) (node (lf 8265006124671624741008) (lf 7084261372214724771856) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 94300641436780481776877608) (lf 7084369471799921393704) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827023) (lf 1062965521945559082) (lf 1827023) (lf 1827023))) (node (node (lf 110512261111943) (lf 3244397) (lf 1044932980823097394) (lf 110512261111943)) (node (lf 97318121824421) (lf 927825091356753944) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362543153) (lf 113254932578350) (lf 4362543153) (lf 4362543153)) (node (lf 16040911015) (lf 846764700003172360) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 100066497314844) (lf 1098968476816965668) (lf 44533509398537)) (node (lf 8707655931444491223180) (lf 1144001175226662940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906513093) (lf 7600959383852160712768) (lf 15906513093) (lf 15906513093)) (node (lf 892977) (lf 792721504743063564) (lf 892977) (lf 892977))) (node (node (lf 10330428896601853558792) (lf 136350381572148) (lf 6936777509209513541680) (lf 10330428896601853558792)) (node (lf 33538930286643) (lf 7600833264370896437278) (lf 33538930286643) (lf 33538930286643)) (node (lf 729159) (lf 122605076414478) (lf 729159) (lf 729159)) (node (lf 140203706269886) (lf 738678309348737038) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 7010609506107596963860) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466222497946) (lf 94561490026540) (lf 104466222497946) (lf 104466222497946)) (node (lf 106994141370981130044981282) (lf 116010422566962) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885804043) (lf 3449251) (lf 936856485370658884) (lf 2885804043)) (node (lf 1400875) (lf 774702702281457688) (lf 1400875) (lf 1400875)) (node (lf 11953940559313576148996) (lf 954876376337989678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 6936741458422261956616) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97317584773261) (lf 819744752982736926) (lf 6494019617145101828134) (lf 97317584773261)) (node (lf 61026049810447) (lf 1116987273641295900) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 8265096218100487585864) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320661) (lf 8560027917512914272268) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 972865490711117960) (lf 1008911876090257472) (lf 8707709976285125509168) (lf 972865490711117960)) (node (lf 33538661720085) (lf 1008893184392462366) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023647) (lf 116009483894820) (lf 2023647) (lf 2023647)) (node (lf 3252619) (lf 8560081961807954444302) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 801730904363253796) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 900799095143563280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 1144008871808237612) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1044951124644003900) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997285959254020) (lf 878288798419763216) (lf 8707610890496253411364) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 900803493190074392) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 927847081589604404) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7231970428395444469768) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 8560136018197622521894) (lf 12013723795)) (node (lf 4362477615) (lf 927841584031383580) (lf 4362477615) (lf 4362477615)) (node (lf 5436416017) (lf 1004392885984198664) (lf 5436416017) (lf 5436416017)) (node (lf 17114783975) (lf 6567833600744187363340) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038557708) (lf 1144030864524427348) (lf 8707908135768241799218) (lf 10478164998020038557708)) (node (lf 93696104703966975552176150) (lf 7822320294045380313118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901657) (lf 1004399484933111844) (lf 8120901657) (lf 8120901657)) (node (lf 3408153) (lf 765699907515662356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 93469226237994) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 9371810759746200797200) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200686117047) (lf 8265042159511796252716) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413))) (node (node (lf 711647915559436422) (lf 878296495538143256) (lf 7674638258362913259556) (lf 711647915559436422)) (node (lf 97318390292621) (lf 7822347312344609701912) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 1117015860944044084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139654017663206) (lf 8707502790911056789516) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3691192343) (lf 10939170862) (lf 846770192461004842) (lf 3691192343)) (node (lf 864788446778294416) (lf 954876376337989660) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 950356287794053132) (lf 1990867) (lf 1990867)) (node (lf 136905708339416) (lf 7231970430594467725324) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 8191210140627843072142) (lf 756683904920027152) (lf 8707718990081450033212) (lf 8191210140627843072142)) (node (lf 35737953558553) (lf 7084324435803647606824) (lf 35737953558553) (lf 35737953558553)) (node (lf 614427) (lf 950356289538883622) (lf 614427) (lf 614427)) (node (lf 3178789) (lf 7674584206371291693076) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 9002803822876323872788) (lf 1138823)) (node (lf 352291) (lf 9371657637358869921808) (lf 352291) (lf 352291)) (node (lf 12819341491) (lf 8265006128515753967656) (lf 12819341491) (lf 12819341491)) (node (lf 6510288977) (lf 950357389721616432) (lf 6510288977) (lf 6510288977))) (node (node (lf 92919001391241) (lf 3408241) (lf 104464342564920) (lf 92919001391241)) (node (lf 128104984289447) (lf 1143997876691763224) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691323553) (lf 139646432870446) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 1062937482117349384) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 113262784528412) (lf 8560136017098110894116) (lf 79724190736521)) (node (lf 26941189349415) (lf 900812289282998300) (lf 26941189349415) (lf 26941189349415)) (node (lf 129756332376260) (lf 9371846814931498893376) (lf 129756332376260) (lf 129756332376260)) (node (lf 13577299093589848621104) (lf 936836692819181580) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10330573028832560988168) (lf 878307492667850806) (lf 9002812845468741419056) (lf 10330573028832560988168)) (node (lf 33538661834789) (lf 9371720695450234617886) (lf 33538661834789) (lf 33538661834789)) (node (lf 581655) (lf 116009215361044) (lf 581655) (lf 581655)) (node (lf 8523817057) (lf 1044923084010487822) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7674701299961603538964) (lf 2483134469)) (node (lf 125905424130181) (lf 8264916043329066860560) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221977645) (lf 927836086473179180) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3219847) (lf 1098986071956291652) (lf 13624254603)) (node (lf 10994736873683535806474) (lf 7600833261072361553944) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490495621) (lf 1008922871206674478) (lf 13490495621) (lf 13490495621)) (node (lf 1117020816129196200) (lf 792708304966385672) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114909770817673) (lf 900827138461597726) (lf 7010555472807673069606) (lf 114909770817673)) (node (lf 61027123585039) (lf 113254932529180) (lf 61027123585039) (lf 61027123585039)) (node (lf 8191291231262545068174) (lf 8265096221399022469198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443547861) (lf 6936723446222775697420) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378251) (lf 1144019869408149568) (lf 7674728336952530599984) (lf 1946378251)) (node (lf 93091568025198314593337364) (lf 7600878300367170224158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023575) (lf 116010289201200) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 846754799298215950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3539273) (lf 936838893184614436) (lf 1006706695)) (node (lf 127005875314855) (lf 1116971880478572560) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356146207) (lf 7822239236948668891180) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047258181) (lf 1071979319478042684) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611021453) (lf 89619861766160) (lf 765702100364902436) (lf 11611021453)) (node (lf 33538393350181) (lf 1143997876691959832) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874309) (lf 1144019866924613684) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 8781496930589865377800) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 107213926809644) (lf 792726996664057898) (lf 46732801155093)) (node (lf 35737416605713) (lf 1144014369366392860) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448465) (lf 950362884595482632) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393785) (lf 7231916387398939181068) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 9003074055346641010738) (lf 10551960982613777399822)) (node (lf 135801968418983) (lf 8265069173412979130398) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 122606552809508) (lf 14564368537) (lf 14564368537)) (node (lf 3522841) (lf 846764700808478740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 1044928582776586282) (lf 40134926016521)) (node (lf 57728185999399) (lf 8265096187314162008080) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325151) (lf 8265069181109560524844) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 6936615357632695353352) (lf 16443547813) (lf 16443547813))) (node (node (lf 927828394321764486) (lf 900827138058944536) (lf 9002803831672416895012) (lf 927828394321764486)) (node (lf 130303739125925) (lf 9371954879332323426328) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 7600923349557583544374) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983758) (lf 6272559594774731063308) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 113262784528430) (lf 7231970447087142141994) (lf 10671562903)) (node (lf 105564995911824) (lf 1008922871206674460) (lf 105564995911824) (lf 105564995911824)) (node (lf 102762089264516544363790356) (lf 950362884863918092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1999084) (lf 8781496932788888633356) (lf 1999084) (lf 1999084))) (node (node (lf 123705863954585) (lf 819734300642738192) (lf 8560226102284798001212) (lf 123705863954585)) (node (lf 66524279136281) (lf 9150359772062875484200) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 1004406082137194534) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 7010510426915794632724) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 8707664924895688933396) (lf 1204363)) (node (lf 1400995) (lf 7379454313390888255504) (lf 1400995) (lf 1400995)) (node (lf 12685041819) (lf 9150485872852442087464) (lf 12685041819) (lf 12685041819)) (node (lf 1013431976446263456) (lf 1004406082808283184) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 6198790635083801870468) (lf 3178869) (lf 129753110380600) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 8264852997332330070040) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115624206496) (lf 1144014369366392878) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500509225) (lf 6936714436824497684488) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 88520417992841) (lf 136350381572124) (lf 8707718976887310499876) (lf 88520417992841)) (node (lf 26941189316623) (lf 94561087356956) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756332327052) (lf 9371873836529263165504) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577880243) (lf 6272631652368769122316) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929289) (lf 1144021519950659638) (lf 1044931877552980016) (lf 88520954929289)) (node (lf 64324987412517) (lf 900806791724908574) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 950356288330924052) (lf 1827033) (lf 1827033)) (node (lf 8523620417) (lf 8707601871202370748430) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 9002947938064399990804) (lf 4630814725)) (node (lf 1026913085091496068) (lf 819734300642885648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11658630518499183001628) (lf 1144008871808188460) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1892547) (lf 122608163455032) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3408255) (lf 1071984265401319528) (lf 11476885643)) (node (lf 1053936882281627786) (lf 9371720692151699734552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302198343) (lf 1144037459110920238) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 7674638242969750470664) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638247921714299016) (lf 1008893184392323102) (lf 846767993437749286) (lf 7674638247921714299016)) (node (lf 1450033) (lf 139646432821276) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 9372062995410194464846) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 846774590507515954) (lf 1269907)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 116011631378500) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 7674692289463813898254) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 765703206855852070) (lf 10134560903)) (node (lf 1035920284480454790) (lf 8264961079325340647440) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216672815) (lf 7379562415175108132908) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 1062977069569114216) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 954852740864573456) (lf 8560054952304818077732) (lf 43432789811215)) (node (lf 59927477755949) (lf 9150404799263056248856) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877828) (lf 1144024264971190324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 8707800026287440527368) (lf 1957999) (lf 1957999))) (node (node (lf 83572884127876) (lf 954857689941966892) (lf 7674638261661448142890) (lf 83572884127876)) (node (lf 4362477609) (lf 1008911876090232860) (lf 4362477609) (lf 4362477609)) (node (lf 15101206729) (lf 1062965519663857672) (lf 15101206729) (lf 15101206729)) (node (lf 8121032761) (lf 801717703244398604) (lf 8121032761) (lf 8121032761))) (node (node (lf 105014166282395) (lf 6346364587667236257808) (lf 1071960072789655608) (lf 105014166282395)) (node (lf 1107989974220161174) (lf 9150539910550412492830) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885001) (lf 1004417077119418404) (lf 16711885001) (lf 16711885001)) (node (lf 3473693) (lf 1062937482922655764) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 96767761121328) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 9371954874934276915216) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260921) (lf 9150539918246993887276) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449927719) (lf 6567707497755597504520) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 8707664933691781955620) (lf 26939175854093)) (node (lf 130304007577765) (lf 86864908501020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925323) (lf 9371810780636921724982) (lf 1925323) (lf 1925323)) (node (lf 909417) (lf 6936642381429482881036) (lf 909417) (lf 909417))) (node (node (lf 12282159251) (lf 136352529055790) (lf 8781496949281563050026) (lf 12282159251)) (node (lf 63225610018867) (lf 1144037459110920220) (lf 63225610018867) (lf 63225610018867)) (node (lf 134704738771141) (lf 950373879980359692) (lf 134704738771141) (lf 134704738771141)) (node (lf 16376496316) (lf 8560172032700990390284) (lf 16376496316) (lf 16376496316))) (node (node (lf 106113677861009) (lf 954842291477118992) (lf 106113677861009) (lf 106113677861009)) (node (lf 31339638497305) (lf 1008898681950552104) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 950357389318963242) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 6936741465019331723284) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 6567833605142233874452) (lf 155655)) (node (lf 1008894837821472912) (lf 711647909048991760) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 66524816023577) (lf 1008898681950601256) (lf 66524816023577) (lf 66524816023577)) (node (lf 1040479) (lf 950367284923760682) (lf 1040479) (lf 1040479))) (node (node (lf 92918464454791) (lf 3309929) (lf 97867272749106) (lf 92918464454791)) (node (lf 57728186064937) (lf 83566373601304) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738222010417) (lf 100059182432302) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257831) (lf 738678308946083848) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 107213926793244) (lf 1044925280483213348) (lf 26939175837705)) (node (lf 130303739076749) (lf 954849988058529820) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906463941) (lf 9150593966940080570422) (lf 15906463941) (lf 15906463941)) (node (lf 7315726417) (lf 738678309214519308) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253401) (lf 113262784528436) (lf 8707800044979138199594) (lf 1253401)) (node (lf 12282388627) (lf 6715389548831227346974) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 1004392886386851854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388927) (lf 6936642382528994508814) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 1044916484390191124) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 774698303832293392) (lf 55528894341157) (lf 55528894341157)) (node (lf 12013887643) (lf 9150593959243499175976) (lf 12013887643) (lf 12013887643)) (node (lf 876647) (lf 1062972119417978928) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399556) (lf 3375481) (lf 1062952876890751036) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 7084306412609045069848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663171) (lf 1116998268757737518) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 8707610875103090622472) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114910844559503) (lf 878296495940796446) (lf 9003056033251550101540) (lf 114910844559503)) (node (lf 61026049810471) (lf 927836086473162780) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 9371954901322555981888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434528969722038816768052) (lf 7010501415318493364236) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 972865490711134356) (lf 954870336271843392) (lf 7231970450385677025328) (lf 972865490711134356)) (node (lf 31339638464533) (lf 864777994169122846) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023635) (lf 950363984912433172) (lf 2023635) (lf 2023635)) (node (lf 3162371) (lf 6936741461720796839950) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 747687708834709540) (lf 10000375941)) (node (lf 30239724199943) (lf 1143993478645399568) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559213) (lf 954857684640104492) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 134155384815672) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 711647908310794256) (lf 747687701855387684) (lf 15944059559941)) (node (lf 59926672416811) (lf 1143997876691910680) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893165191) (lf 1116992771199516724) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 936823494652919816) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 1071947978161717286) (lf 10134659219)) (node (lf 26941189333009) (lf 136347495333916) (lf 26941189333009) (lf 26941189333009)) (node (lf 5436465169) (lf 950336496316022792) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 8707628891700623392780) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020038606868) (lf 1008922875703066708) (lf 8781496953679609561138) (lf 10478164998020038606868)) (node (lf 65425170161715) (lf 9150449838557864919070) (lf 65425170161715) (lf 65425170161715)) (node (lf 6510288921) (lf 950352990869733412) (lf 6510288921) (lf 6510288921)) (node (lf 3457297) (lf 8781587005880947834894) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 1062940782262845478) (lf 13355835527)) (node (lf 31338833174565) (lf 7822284257551779889168) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 6493884492663606050824) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365063) (lf 107212584484888) (lf 792723698129174564) (lf 87420906365063)) (node (lf 59927477723149) (lf 9150449835259330035736) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455598217) (lf 1008922871206674484) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485263) (lf 6272532573176966791180) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558434312324) (lf 1116999921515298860) (lf 6936777505910978658346) (lf 116558434312324)) (node (lf 97318390276241) (lf 1008916274136809500) (lf 97318390276241) (lf 97318390276241)) (node (lf 696403) (lf 1004392886252634124) (lf 696403) (lf 696403)) (node (lf 136905708437736) (lf 1062926485121597452) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8191075032088930599054) (lf 9150269686876188377104) (lf 1071986461069115448) (lf 8191075032088930599054)) (node (lf 31339772813337) (lf 774711497971826728) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 1098994318561935396) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 6567779561946705330196) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 8560081965106489327636) (lf 1204357)) (node (lf 1008911880453030032) (lf 7822131135164449013776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 94300641405253634983526424) (lf 9150404808059149271080) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2089183) (lf 1062972119015325738) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432581) (lf 3309933) (lf 1062947379332612146) (lf 84122371432581)) (node (lf 92919941079177) (lf 954846689523630104) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779568176) (lf 116553870114862) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 882793497022201864) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750796) (lf 105564055535644) (lf 7010609514903689986084) (lf 10035389090457605750796)) (node (lf 8707709976289488486540) (lf 774711497837576220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027366541) (lf 7822320312737077985344) (lf 14027366541) (lf 14027366541)) (node (lf 860241) (lf 87970325921804) (lf 860241) (lf 860241))) (node (node (lf 10330573011789929414664) (lf 139648916504628) (lf 8560090987698906873904) (lf 10330573011789929414664)) (node (lf 31339638579237) (lf 7822194193255813709854) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 950362884998135822) (lf 974937) (lf 974937)) (node (lf 1148553160883421374) (lf 765699907113009166) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483101701) (lf 3211583) (lf 7674692292762348781588) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 7379472327789397770256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103366039781530) (lf 819749693805674540) (lf 103366039781530) (lf 103366039781530)) (node (lf 1892581) (lf 122607492333618) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3506553) (lf 1044942876427747396) (lf 9597722763)) (node (lf 10994466657705893576714) (lf 6715389545532692463640) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 97926681115941660810297348) (lf 1008919572671741998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425576) (lf 7231889363602151653384) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114909770817677) (lf 878301993499017246) (lf 6936741474914936373286) (lf 114909770817677)) (node (lf 34637770711055) (lf 1144008871808172060) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 9150539933640156676168) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662549) (lf 8707601870102859120652) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 8781496952580097933360) (lf 1269787)) (node (lf 64325524299813) (lf 1116979577059967006) (lf 64325524299813) (lf 64325524299813)) (node (lf 1826967) (lf 122606553661476) (lf 1826967) (lf 1826967)) (node (lf 3285391) (lf 8707655914397899292686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 90170691354660) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 927820693310439440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 7084369473998944649260) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 1044957721713770556) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 774708755769425936) (lf 8781397866791225835556) (lf 9731940491)) (node (lf 33538124898317) (lf 954846689523826712) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259987013) (lf 954868679756480564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639370194860933164) (lf 7674692286165279014920) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1220629) (lf 1008898686447255592) (lf 8781496947082539794470) (lf 1220629)) (node (lf 3288719377) (lf 954863182198259740) (lf 3288719377) (lf 3288719377)) (node (lf 6510223377) (lf 950352988990685192) (lf 6510223377) (lf 6510223377)) (node (lf 17114783927) (lf 792710503989641228) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 8781695112063214223410) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 8265042151815214858270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 950357388916310052) (lf 15101272277) (lf 15101272277)) (node (lf 3424537) (lf 792721505279934484) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424599) (lf 846770199171924010) (lf 1122313)) (node (lf 26940786663433) (lf 7822320286348798918672) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117023) (lf 9150485875051465343020) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676933) (lf 8559919828922833928200) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600770206283894702214) (lf 878301993096364056) (lf 8560081973902582349860) (lf 7600770206283894702214)) (node (lf 130304007577771) (lf 8265096191712208519192) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 1144037459110920244) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407344877774) (lf 720657313635139596) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691241495) (lf 13086654510) (lf 1062942977796014122) (lf 3691241495)) (node (lf 105564995944616) (lf 1008919572671741980) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728659) (lf 1004399483322499084) (lf 1728659) (lf 1728659)) (node (lf 136905574121688) (lf 7674692288364302270476) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 8191210140077751713934) (lf 774698303697944592) (lf 8781505966376422457404) (lf 8191210140077751713934)) (node (lf 66524816023607) (lf 7379472340983537303592) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007643) (lf 1004399485067329574) (lf 1007643) (lf 1007643)) (node (lf 3195173) (lf 8707601874500905631764) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 801722101290909716) (lf 1204359)) (node (lf 417827) (lf 6346436645261274316816) (lf 417827) (lf 417827)) (node (lf 12819341483) (lf 9150449844055423057960) (lf 12819341483) (lf 12819341483)) (node (lf 12986944728738600517712) (lf 116010288349232) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3441009) (lf 107762877497400) (lf 110511187435657)) (node (lf 128104447402121) (lf 6346391613663047041048) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557105825) (lf 954863182198259758) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032777) (lf 1071944681372106760) (lf 8121032777) (lf 8121032777))) (node (node (lf 88520417992845) (lf 116561319460892) (lf 8707709969688055742500) (lf 88520417992845)) (node (lf 34637904994347) (lf 1008898681950502940) (lf 34637904994347) (lf 34637904994347)) (node (lf 114362766885004) (lf 7822347334334842257472) (lf 114362766885004) (lf 114362766885004)) (node (lf 7852679219) (lf 1044923083876270092) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560971784) (lf 927848737836482614) (lf 846773490995888176) (lf 10330573028832560971784)) (node (lf 33538661834773) (lf 86864908632094) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 950349691261059092) (lf 974871) (lf 974871)) (node (lf 8523817025) (lf 1071944681774759950) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 8781532965983954173972) (lf 4630618117)) (node (lf 774711505958748292) (lf 9150359758868735950864) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738221977629) (lf 954857684640055340) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 1098994319501459506) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 3416479) (lf 1044949473497514064) (lf 10403045515)) (node (lf 10994736874783047434250) (lf 7822194189957278826520) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15369674949) (lf 1117009263874179118) (lf 15369674949) (lf 15369674949)) (node (lf 1117020815994978472) (lf 6936768480020026228744) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114910844559497) (lf 927848736225869854) (lf 8560081975002093977638) (lf 114910844559497)) (node (lf 91277957880799342247591950) (lf 116553870065692) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781650092566125297806) (lf 9150539936938691559502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004498644) (lf 6494019602851450667020) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671579283) (lf 1144021520621748288) (lf 8560172052492199690288) (lf 10671579283)) (node (lf 93091568007182266614972436) (lf 7822239229252087496734) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002143725928598) (lf 116010423418930) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178761) (lf 936826793187803150) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 1044925284241702948) (lf 2617319431)) (node (lf 127005875298439) (lf 1143993478645448720) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956079) (lf 8264961094718503436332) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047258149) (lf 1098994320172548156) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 107212047810576) (lf 6936741473815424745508) (lf 774698310208405636)) (node (lf 26941055082509) (lf 7084369463003828371480) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 927851479636181044) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 7674701293364533772296) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 6936768498711723900970) (lf 46732801187861)) (node (lf 4362477613) (lf 900825483422728220) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 1004406080123928584) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131113) (lf 8560081960708442816524) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960982613777367054) (lf 1144050657881211000) (lf 936852081955274808) (lf 10551960982613777367054)) (node (lf 105015642742935) (lf 9150512888952648220702) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 950362886474530852) (lf 15101272265) (lf 15101272265)) (node (lf 3375389) (lf 882793497827508244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 1062942981286101034) (lf 40134926082057)) (node (lf 57727112241161) (lf 9150539902853831098384) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551833759) (lf 9150512896649229615148) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 7674485120582419595272) (lf 15369543845) (lf 15369543845))) (node (node (lf 927828394254614662) (lf 927848735823216664) (lf 801730897383931940) (lf 927828394254614662)) (node (lf 130303739125901) (lf 9372062965723380514840) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 7822284278442500816950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976937) (lf 6493920523659648335884) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268893319) (lf 116561319460910) (lf 7674692304856976687146) (lf 10268893319)) (node (lf 864788446778294416) (lf 1117009263874179100) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762974726248130400632852) (lf 1004406080392364044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1999036) (lf 9002857861673805905932) (lf 1999036) (lf 1999036))) (node (node (lf 106113677910161) (lf 864770297587531792) (lf 8781587031169715273788) (lf 106113677910161)) (node (lf 35737953542185) (lf 9371720700947792756776) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 1062965521677123622) (lf 1728667) (lf 1728667)) (node (lf 3326245) (lf 6494019607249497178132) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 9002812830075578630164) (lf 1335435)) (node (lf 1466531) (lf 7822176171160722800656) (lf 1466531) (lf 1466531)) (node (lf 12684976283) (lf 9371873823335123632168) (lf 12684976283) (lf 12684976283)) (node (lf 123709958062240) (lf 950363986791481392) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7379382255801213173892) (lf 3195253) (lf 134151156957240) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 9150296712871999160344) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115489988768) (lf 900825483422728238) (lf 106115489988768) (lf 106115489988768)) (node (lf 108807751456828358694338600) (lf 7231862342004387381256) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97316511015049) (lf 136352529055772) (lf 8707800041680603316260) (lf 97316511015049)) (node (lf 61026184060967) (lf 94561490010140) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 8265096213702441074752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1108019665060905138) (lf 6493992581253686394892) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 88520954912905) (lf 900825489529700416) (lf 1062946276330897456) (lf 88520954912905)) (node (lf 64324987412501) (lf 954849988058660894) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 116008409301012) (lf 1777863) (lf 1777863)) (node (lf 991329) (lf 6494001589552452780046) (lf 991329) (lf 991329)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8707908119275567382548) (lf 9463472261)) (node (lf 1026915284114751620) (lf 864770297587679248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1423172670715232300) (lf 819749693805723692) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1892515) (lf 127558314950712) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3473791) (lf 1099005863165591656) (lf 13624500363)) (node (lf 1417261) (lf 83566373748760) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 1144050653250650158) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 8560081958509419560968) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850312) (lf 1008895937332641822) (lf 855775192826708006) (lf 7674638256168252850312)) (node (lf 35737416622125) (lf 100059182432284) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465225) (lf 9150593983432754987092) (lf 5436465225) (lf 5436465225)) (node (lf 8523800631) (lf 7010528436916257636364) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 954876383787122766) (lf 1044932977064607794) (lf 1269899)) (node (lf 31339772796967) (lf 7379562407478526738462) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 127558315409512) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 8560136005003482988558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 792724804620124198) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 9150404794865009737744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 7600923344060025405484) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 1099008065611399276) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863553039) (lf 954870333050617872) (lf 8707628904894762926116) (lf 43433863553039)) (node (lf 59926672416781) (lf 7379562404179991855128) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 954876376337989684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523735119) (lf 8781587002582412951560) (lf 8523735119) (lf 8523735119))) (node (node (lf 954846693886673028) (lf 954870334929666092) (lf 8560081977201117233194) (lf 954846693886673028)) (node (lf 3288670225) (lf 1116998268757737500) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 950340894631034892) (lf 14027399313) (lf 14027399313)) (node (lf 113643491687329514818043960) (lf 6936777489418304241676) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 105014166282391) (lf 684626311687372816) (lf 1098981670956531768) (lf 105014166282391)) (node (lf 1107986125593821334) (lf 9371900839435329765406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564270233) (lf 1044957720103157796) (lf 14564270233) (lf 14564270233)) (node (lf 3522845) (lf 1071944682177413140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 846773497706807344) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 9372062961325334003728) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592317) (lf 9371900847131911159852) (lf 4362592317) (lf 4362592317)) (node (lf 6912794663) (lf 666607515399782408) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898509) (lf 1116999920173121560) (lf 8781451909986754379812) (lf 44531361898509)) (node (lf 103915728511117) (lf 819741997224149020) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663115) (lf 9371873831031705026614) (lf 1663115) (lf 1663115)) (node (lf 7449944113) (lf 7010429357724455305228) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671546503) (lf 139648916504622) (lf 8707718980185845383210) (lf 10671546503)) (node (lf 11289650596080848748562) (lf 1144050653250650140) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 134704470204565) (lf 1004417075508805644) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 8560226075896518934540) (lf 2089087) (lf 2089087))) (node (node (lf 123705863905425) (lf 1008885487810871312) (lf 123705863905425) (lf 123705863905425)) (node (lf 66524279119913) (lf 1116985074618056744) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321693) (lf 116009885696042) (lf 6510321693) (lf 6510321693)) (node (lf 3162411) (lf 7674611227969055965204) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 792714902036152340) (lf 77978150488493595035746308)) (node (lf 1008911880453079192) (lf 711647909451644944) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 66524279021593) (lf 1116985074618105896) (lf 66524279021593) (lf 66524279021593)) (node (lf 778271) (lf 950373881993625642) (lf 778271) (lf 778271))) (node (node (lf 92919001325703) (lf 3342697) (lf 846774597218435122) (lf 92919001325703)) (node (lf 57727649128457) (lf 819738698689249304) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575929) (lf 105557411659822) (lf 4362575929) (lf 4362575929)) (node (lf 16577847527) (lf 765699906710355976) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 13086605340) (lf 1062939679261130788) (lf 44531361882121)) (node (lf 6936768500368374268044) (lf 1008893184392282140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624713357) (lf 9371954895824997842998) (lf 13624713357) (lf 13624713357)) (node (lf 7315726385) (lf 747685508469276684) (lf 7315726385) (lf 7315726385))) (node (node (lf 31337759301641) (lf 123156241842228) (lf 9003074050948594499626) (lf 31337759301641)) (node (lf 16308953267) (lf 7084324430306089467934) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 950352989393338382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204243271902) (lf 7010429358823966933006) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1089541) (lf 3178813) (lf 1062930883168108564) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 774698304234946576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 104466222563498) (lf 9371954888128416448552) (lf 104466222563498) (lf 104466222563498)) (node (lf 942183) (lf 1071972721602969648) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3408249) (lf 1071960076145508412) (lf 1138699)) (node (lf 1044931881915957384) (lf 7822176175558769311768) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1613893) (lf 1144019866924613678) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 8781397851398063046664) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520417976457) (lf 89620801290270) (lf 8781713118765142343716) (lf 88520417976457)) (node (lf 34637770743823) (lf 954857684640038940) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967755) (lf 9372062987713613070400) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724918087123332661300) (lf 7231862344203410636812) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 972861642219094152) (lf 1008911876090232867) (lf 7674692308155511570480) (lf 972861642219094152)) (node (lf 64325255864357) (lf 927828389891833886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728663) (lf 1062965520469164052) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 792711603501269006) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 765702107344224292) (lf 11074117765)) (node (lf 56628540203047) (lf 819734300642934800) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581245) (lf 1008900880973856812) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 950363987596787772) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 734173610343907344) (lf 6936723459416915230756) (lf 24740957921293)) (node (lf 33538124898341) (lf 819738698689445912) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503777927) (lf 1144014369366392884) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 1062924286098341896) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 774711505823563816) (lf 7010609516003201613862) (lf 10403094675)) (node (lf 3288719401) (lf 139646432870428) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 1004380791356112904) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 8781415867995595816972) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606860) (lf 1008922877850550356) (lf 9002857882564526833714) (lf 10478164998020038606860)) (node (lf 93694038668630720082395158) (lf 9371810767442782191646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901705) (lf 1004396186398179364) (lf 8120901705) (lf 8120901705)) (node (lf 3522833) (lf 738678309751390228) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 792727003643379754) (lf 11208417415)) (node (lf 22542605918217) (lf 8265006115321614434320) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114341567) (lf 7600959372857044434988) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 6936606350433440595976) (lf 15638241477) (lf 15638241477))) (node (node (lf 113809185431687) (lf 878288798956634136) (lf 6936768495413189017636) (lf 113809185431687)) (node (lf 90673421238059478307602444) (lf 9371810764144247308312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 1117009263874179124) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452495) (lf 6493893502061884063756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 8707664936990316838954) (lf 1237015)) (node (lf 106114751766673) (lf 1117002666804314140) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 950352989259120652) (lf 1745107) (lf 1745107)) (node (lf 136905708437720) (lf 1098955282677432332) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8191210140627843104918) (lf 9371630615761105649680) (lf 1099008059235991608) (lf 8191210140627843104918)) (node (lf 66524279136309) (lf 774711498374479912) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 1099000915631702052) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 738671706507608084) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 8707655917696434176020) (lf 1335429)) (node (lf 303139) (lf 8264852992934283558928) (lf 303139) (lf 303139)) (node (lf 94300641436780481776779288) (lf 7379562412976084877352) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1826975) (lf 1071972721200316458) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 3285391) (lf 1098976176351641650) (lf 92918464454789)) (node (lf 128104447402149) (lf 1008889885857382424) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691421873) (lf 123151745187886) (lf 106115691421873) (lf 106115691421873)) (node (lf 15503777959) (lf 936836692550746120) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750792) (lf 107215269134364) (lf 7231970443788607258660) (lf 10035389090457605750792)) (node (lf 8707709974640019669132) (lf 92362466721820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513037) (lf 8265042170506912530496) (lf 15906513037) (lf 15906513037)) (node (lf 860209) (lf 846764700271607820) (lf 860209) (lf 860209))) (node (node (lf 10330573028832560988180) (lf 139651063988276) (lf 8707664940288851722288) (lf 10330573028832560988180)) (node (lf 31339638579221) (lf 8264916051025648255006) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 1004406080526581774) (lf 729111) (lf 729111)) (node (lf 1148553160883421374) (lf 87970460139534) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8781496937186935144468) (lf 4630585349)) (node (lf 95119098552453) (lf 7600833256674315042832) (lf 95119098552453) (lf 95119098552453)) (node (lf 104465551409306) (lf 864785690750468140) (lf 104465551409306) (lf 104465551409306)) (node (lf 1925349) (lf 950362887414054962) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3539321) (lf 1062957274937262148) (lf 10403029131)) (node (lf 10994736874783114616866) (lf 7084324427007554584600) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 11953940565910645915652) (lf 1117005965339246638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1049465172316979368) (lf 7674611221371986198536) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559501) (lf 864780749256523806) (lf 792724797640802342) (lf 114910844559501)) (node (lf 61027123585063) (lf 3490037788) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 9371900862525073948744) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114405) (lf 8781388846397831544844) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080612379) (lf 1116998271643877440) (lf 8707718983484380266544) (lf 2080612379)) (node (lf 64325524299797) (lf 1144001175226843166) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023623) (lf 116009886548010) (lf 2023623) (lf 2023623)) (node (lf 3293443) (lf 8781442890692871716878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 846766900637040676) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 954842291477315600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211743) (lf 7379517379178834346028) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315726437) (lf 1062972120223285308) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 878296495001272336) (lf 6494019616045590200356) (lf 11610988683)) (node (lf 59927477723179) (lf 1008889885857579032) (lf 59927477723179) (lf 59927477723179)) (node (lf 40136939708425) (lf 1008911876090232884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 8560136001704948105224) (lf 1941739) (lf 1941739))) (node (node (lf 29139004497941) (lf 1116999921246863400) (lf 8781587019075087368230) (lf 29139004497941)) (node (lf 26941055115281) (lf 1008906378532012060) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448521) (lf 1004399483054063624) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 6936768482219049484300) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960965571011592206) (lf 1117015865977405536) (lf 9003056040948131495986) (lf 10551960965571011592206)) (node (lf 105015642841255) (lf 9371846796239801221150) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1004400584444756004) (lf 14564368585) (lf 14564368585)) (node (lf 3473689) (lf 801728704534691860) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 882798996190953514) (lf 22541666230281)) (node (lf 57727649128487) (lf 9150485859658302554128) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292319) (lf 9371846803936382615596) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 8707493781512778776584) (lf 15906676901) (lf 15906676901))) (node (node (lf 927820697673220230) (lf 864780748853870616) (lf 8707655926492527198244) (lf 927820697673220230)) (node (lf 103915460059301) (lf 9150539907251877609496) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 1144050653250650164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654017663182) (lf 6051198665889813790732) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 3691175943) (lf 100066497314862) (lf 1098971775351849002) (lf 3691175943)) (node (lf 97318323159184) (lf 1117005965339246620) (lf 97318323159184) (lf 97318323159184)) (node (lf 1744981) (lf 116007872430092) (lf 1744981) (lf 1744981)) (node (lf 8523833451) (lf 8560136003903971360780) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521357598865) (lf 79167924437008) (lf 7674728343549600366652) (lf 88521357598865)) (node (lf 31339772715033) (lf 7822194198753371848744) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 122606687027238) (lf 1827019) (lf 1827019)) (node (lf 3227941) (lf 8781388850795878055956) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 6936777493816350752788) (lf 1335431)) (node (lf 1351843) (lf 756683905725431824) (lf 1351843) (lf 1351843)) (node (lf 12819341467) (lf 9371810772940340330536) (lf 12819341467) (lf 12819341467)) (node (lf 123709622460577) (lf 122607358115888) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110512261177481) (lf 3457393) (lf 114359947362360) (lf 110512261177481)) (node (lf 97318121808009) (lf 7084261376612771282968) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115624304816) (lf 1008906378532012078) (lf 106115624304816) (lf 106115624304816)) (node (lf 8121032745) (lf 6272631650169745866760) (lf 8121032745) (lf 8121032745))) (node (node (lf 97316511015053) (lf 123156241842204) (lf 8781496945983028166692) (lf 97316511015053)) (node (lf 26941189349391) (lf 1116985074618007580) (lf 26941189349391) (lf 26941189349391)) (node (lf 129756332376204) (lf 8265069192104676802624) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577896691) (lf 1062937482385784844) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954929301) (lf 1008913531129298998) (lf 855780690384846896) (lf 88520954929301)) (node (lf 64325524299827) (lf 819741997224280094) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038938879508502) (lf 1004392886789505044) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1040481) (lf 6567779558648170446862) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 8560226080294565445652) (lf 2483200005)) (node (lf 1026915284316102818) (lf 9371720687753653223440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738221912093) (lf 1008900880973807660) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 1099000916571226162) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3359103) (lf 1098992669026058320) (lf 11476787339)) (node (lf 11611234443) (lf 8264916047727113371672) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 1144030862041055278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 7010555456314998652936) (lf 1925227) (lf 1925227))) (node (node (lf 114910844690577) (lf 954852741804097566) (lf 8781442903887011250214) (lf 114910844690577)) (node (lf 91277957943850287122169870) (lf 123151745138716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 9371900865823608832078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 6567806579146423091212) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 954873085252239432) (lf 8560226095687728234544) (lf 10671579275)) (node (lf 93091568025196665124454420) (lf 8264961087021922041886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 14161281080) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1071934784022183950) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 1062939682751217700) (lf 2617368583)) (node (lf 819747502366670982) (lf 7084369458605781860368) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823350956063) (lf 9150404810258172526636) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852630117) (lf 1062965523690389572) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 864780748316999696) (lf 7010528450110397169700) (lf 1171471)) (node (lf 59926672416805) (lf 7379517368183718068248) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 1008916274136809524) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 878307491996762156) (lf 7010555475006696325162) (lf 117108257235091)) (node (lf 3288702993) (lf 927847081589604380) (lf 3288702993) (lf 3288702993)) (node (lf 114912858284177) (lf 950373879711924232) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121131065) (lf 8707655913298387664908) (lf 8121131065) (lf 8121131065))) (node (node (lf 86441664369572064459407374) (lf 684626310076760080) (lf 1044938474622779448) (lf 86441664369572064459407374)) (node (lf 855784546461073558) (lf 9371873817837565493278) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 1004406082002976804) (lf 16711950553) (lf 16711950553)) (node (lf 3391773) (lf 936836693356052500) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 1071950180540858410) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 9371900831738748370960) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019871287656606) (lf 9371873825534146887724) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892455) (lf 8781289765007005958152) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 954852741401444376) (lf 6936777502612443775012) (lf 1187857)) (node (lf 103915728511141) (lf 774706000279355420) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 6567707499954620760076) (lf 909421) (lf 909421))) (node (node (lf 12282175639) (lf 123156241842222) (lf 8560136020396645777450) (lf 12282175639)) (node (lf 1466419) (lf 1144030862041055260) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 950363984375562252) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1933500) (lf 8707718963693170966540) (lf 1933500) (lf 1933500))) (node (node (lf 123705863954577) (lf 900799095143366672) (lf 8781695117560772362300) (lf 123705863954577)) (node (lf 35737953542169) (lf 864783491727212584) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 950356289807319082) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 6567806583544469602324) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 846758097833099284) (lf 1597579)) (node (lf 1351717) (lf 8264898028930557345808) (lf 1351717) (lf 1351717)) (node (lf 12819259563) (lf 8265096200508301541416) (lf 12819259563) (lf 12819259563)) (node (lf 123709957996704) (lf 950367285326413872) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7379454313395251101828) (lf 3228021) (lf 882808891795603516) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 6346436649659320827928) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 565315) (lf 927847081589604398) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 8707601867903835865096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114908697059465) (lf 139648916504604) (lf 8781587017975575740452) (lf 114908697059465)) (node (lf 61026184060943) (lf 819749693805658140) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 9150539929242110165056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 6567779557548658819084) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 1071953475719856176) (lf 119307280490633)) (node (lf 33538930286629) (lf 1008893184392413214) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023641) (lf 122605479067668) (lf 2023641) (lf 2023641)) (node (lf 991297) (lf 6936723447322287325198) (lf 991297) (lf 991297)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 8781695095570539806740) (lf 10000343173)) (node (lf 1368103) (lf 954842291477266448) (lf 1368103) (lf 1368103)) (node (lf 1423172670715232284) (lf 864785690750517292) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1990891) (lf 129756532932664) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 878285499884830736) (lf 1099008062188847212) (lf 1155085)) (node (lf 26941055131685) (lf 864774695634190360) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 864791188308672564) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 6936777487219280986120) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252833928) (lf 1008893184392585246) (lf 936839987327336486) (lf 7674638256168252833928)) (node (lf 26941189365777) (lf 105557411659804) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523123217) (lf 9371954912317672259668) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130803) (lf 7231889365801174908940) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 1062947375842525234) (lf 33537050976269)) (node (lf 34638441930791) (lf 7600923336363444011038) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 129756533358700) (lf 5973385241) (lf 5973385241)) (node (lf 3375377) (lf 8707709957593427836942) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 91270202982438) (lf 13355786375)) (node (lf 1035927981061849222) (lf 9371765723749927010320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216607263) (lf 7822284272944942678060) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 720652915320127496) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 1116999919636250640) (lf 8781415881189735350308) (lf 43433863667727)) (node (lf 33538124849165) (lf 7600923333064909127704) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 1008919572671742004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523735087) (lf 9002947931467330224136) (lf 8523735087) (lf 8523735087))) (node (node (lf 116558434312338) (lf 1008900885470511148) (lf 8707655929791062081578) (lf 116558434312338)) (node (lf 4362477585) (lf 1144019866924613660) (lf 4362477585) (lf 4362477585)) (node (lf 15101206673) (lf 1004384090159480844) (lf 15101206673) (lf 15101206673)) (node (lf 136905775554793) (lf 8707664920497642422284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014166282383) (lf 7084234350616960499728) (lf 1044949469739221048) (lf 105014166282383)) (node (lf 1107989974220062870) (lf 9150593953745941037086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 1062972118612672548) (lf 16711884953) (lf 16711884953)) (node (lf 3359007) (lf 1098966279941685268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869320014209030) (lf 3309923) (lf 882802294725836848) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 711652306021744664) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356228145) (lf 9150593961442522431532) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 6936642379230459625480) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854089) (lf 1144021517937393688) (lf 9002812838871671652388) (lf 26939175854089)) (node (lf 130304007577741) (lf 864777994168942620) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 8265096208204882935862) (lf 13893197963) (lf 13893197963)) (node (lf 909393) (lf 7674512144379207122956) (lf 909393) (lf 909393))) (node (node (lf 12282224791) (lf 100066497314868) (lf 7674728333653995716650) (lf 12282224791)) (node (lf 11289920813158069854242) (lf 6346436652957855711262) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1098997070630109380) (lf 1062972117002059788) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800639) (lf 8707800028486463782924) (lf 8523800639) (lf 8523800639))) (node (node (lf 123708011454617) (lf 1116971880478375952) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524279119897) (lf 1144006672784932904) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241820701) (lf 950362886877184042) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 8707628896098669903892) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1106053) (lf 3178801) (lf 6936768486617095995412) (lf 1106053)) (node (lf 1008911880453079184) (lf 6715326490739862650896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 94298575369917379513745432) (lf 1144006672784982056) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1843423) (lf 1044951123436044330) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370119) (lf 3178861) (lf 936846589766008882) (lf 110511187370119)) (node (lf 57728185999369) (lf 864774695634042904) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362575921) (lf 109955995041838) (lf 4362575921) (lf 4362575921)) (node (lf 16040911047) (lf 792721504474628104) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398541) (lf 10939170844) (lf 1071946878650089508) (lf 44533509398541)) (node (lf 8707709976289488486564) (lf 1116979577059786780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906463885) (lf 9372062982216054931510) (lf 15906463885) (lf 15906463885)) (node (lf 893009) (lf 765699906978791436) (lf 893009) (lf 893009))) (node (node (lf 31337759285257) (lf 123158389325876) (lf 801737494453698608) (lf 31337759285257)) (node (lf 1089971177395601554) (lf 7379472335485979164702) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778329) (lf 950356287928270862) (lf 778329) (lf 778329)) (node (lf 140204243140798) (lf 8781316789903305113614) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 872488965) (lf 3244349) (lf 1098959680723943444) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 6715389541134645952528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 104466222563482) (lf 9372062974519473537064) (lf 104466222563482) (lf 104466222563482)) (node (lf 942187) (lf 1098994319367241776) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3424633) (lf 1098981673909780540) (lf 2885787659)) (node (lf 1044931881915941000) (lf 774702701878804504) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 11953868501719538221060) (lf 1144024264971190318) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835670185) (lf 6494019600652427411464) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316510998665) (lf 107212987334686) (lf 9003074047650059616292) (lf 97316510998665)) (node (lf 61027123585067) (lf 1008900880973791260) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 7822347338732888768584) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114419) (lf 7674584201973245181964) (lf 16712114419) (lf 16712114419))) (node (node (lf 972865490711134344) (lf 1008911880586788928) (lf 8560136023695180660784) (lf 972865490711134344)) (node (lf 64325255864341) (lf 954849988058710046) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827015) (lf 1062972117538930708) (lf 1827015) (lf 1827015)) (node (lf 3219847) (lf 6936768483318561112078) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 792723705108496420) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 864770297587728400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548461) (lf 1116987273641361452) (lf 1548461) (lf 1548461)) (node (lf 1597603) (lf 950367286131720252) (lf 1597603) (lf 1597603))) (node (node (lf 9887652990688889487364) (lf 711647910458277904) (lf 8560036937906308562980) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 864774695634239512) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 900825483422728244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458493610) (lf 7010609499510527197192) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013707411) (lf 878296496611885096) (lf 7674692302657953431590) (lf 12013707411)) (node (lf 35737416622097) (lf 864791188308672540) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 116009215262728) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 9002776796880513089548) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 1117009268907638868) (lf 9002947954557074407474) (lf 85837127663780156267462668)) (node (lf 93696104730989123407855638) (lf 7600959365160463040542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 950356289404665892) (lf 5973286937) (lf 5973286937)) (node (lf 3375385) (lf 747685509006147604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 801734202898137130) (lf 13356032135)) (node (lf 57727112241189) (lf 9150449830861283524624) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372703) (lf 7822320301741961707564) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 7231754255613330292744) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 774708756306296856) (lf 7010555471708161441828) (lf 113810124972175)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 1144030862041055284) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983758) (lf 6936615359831718608908) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080579607) (lf 1144021519279570988) (lf 9002812842170206535722) (lf 2080579607)) (node (lf 106114751733905) (lf 1144024264971190300) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 1004396184787566604) (lf 1728707) (lf 1728707)) (node (lf 1121531563521933528) (lf 7010609501709550452748) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843104910) (lf 711647907975233552) (lf 7674701321951836094524) (lf 8191210140627843104910)) (node (lf 35737953558569) (lf 6715389554328785485864) (lf 35737953558569) (lf 35737953558569)) (node (lf 679963) (lf 950352991003951142) (lf 679963) (lf 679963)) (node (lf 3522847) (lf 6936714443421567451156) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 8781442893991406600212) (lf 1597573)) (node (lf 319523) (lf 9150296708473952649232) (lf 319523) (lf 319523)) (node (lf 94300641436780481642561560) (lf 7600923341861002149928) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1843297) (lf 1098994318964588586) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3375473) (lf 103364830920760) (lf 92919001325701)) (node (lf 97318121824393) (lf 1116976278524887064) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421857) (lf 136347495333934) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 1044923083607834632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605734408) (lf 109964249595932) (lf 7674692301558441803812) (lf 10035389090457605734408)) (node (lf 8707709976289488437388) (lf 864783491727163420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906414733) (lf 9150485886046581620800) (lf 15906414733) (lf 15906414733)) (node (lf 663601) (lf 882793497290637324) (lf 663601) (lf 663601))) (node (node (lf 84628054252196339615170568) (lf 864791194952532022) (lf 8781451916583824146480) (lf 84628054252196339615170568)) (node (lf 64325255864371) (lf 9150359766565317345310) (lf 64325255864371) (lf 64325255864371)) (node (lf 974931) (lf 1044957718626762766) (lf 974931) (lf 974931)) (node (lf 1040505) (lf 846764700405825550) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 9002857866071852417044) (lf 1409392645)) (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 900814488306303020) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1062965522482430002) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3187075) (lf 1071964474192019524) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 7379472332187444281368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295834821) (lf 1144027563506122798) (lf 14295834821) (lf 14295834821)) (node (lf 9150634525732254580904) (lf 8560054936911655288840) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97317584773257) (lf 878307491057238046) (lf 6936768496512700645414) (lf 97317584773257)) (node (lf 61026049777679) (lf 105557411610652) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 9372062992111659581512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114389) (lf 9002749775282748817420) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946378259) (lf 1116999922857476160) (lf 8781505959779352690736) (lf 1946378259)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 122606956314666) (lf 1630359) (lf 1630359)) (node (lf 3326211) (lf 8781451897892126474254) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3457353) (lf 882795697656070180) (lf 1105927)) (node (lf 100616656707719) (lf 1008885487811067920) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956087) (lf 7600878308063751618604) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852597349) (lf 1071972722408276028) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 107212047761424) (lf 6567806592340562624548) (lf 9731940485)) (node (lf 59926403964941) (lf 1116976278525083672) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 1116998268757737524) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 8707709954294892953608) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 94568939110444) (lf 6567833617236861780010) (lf 46731190542357)) (node (lf 3288703017) (lf 1116992771199516700) (lf 3288703017) (lf 3288703017)) (node (lf 15101206735) (lf 122604673761288) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 8781713126461723738162) (lf 10551960982613777399830)) (node (lf 105015642841239) (lf 7822347315643144585246) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 116009483042852) (lf 16711885013) (lf 16711885013)) (node (lf 3490073) (lf 87970862792724) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 936842191719497770) (lf 40133852274697)) (node (lf 31338833174537) (lf 9150512881256066826256) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325175) (lf 7822347323339725979692) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 720654014831771656) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394321764490) (lf 878307490654584856) (lf 8781442902787499622436) (lf 927828394321764490)) (node (lf 95119232770189) (lf 9371900836136794882072) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139654017630414) (lf 6124985642184786214924) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10268893331) (lf 105564055535662) (lf 7010609518202224869418) (lf 10268893331)) (node (lf 105564995944592) (lf 1144027563506122780) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135043605) (lf 122604942196748) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443613373) (lf 8707709956493916209164) (lf 16443613373) (lf 16443613373))) (node (node (lf 106113677910169) (lf 79168327090192) (lf 8560172059089269456956) (lf 106113677910169)) (node (lf 66524279136297) (lf 8264916056523206393896) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 950362886608748582) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 9002749779680795328532) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 7674647256766074994708) (lf 1597575)) (node (lf 1368227) (lf 7084306408210998558736) (lf 1368227) (lf 1368227)) (node (lf 12685041835) (lf 7822320299542938452008) (lf 12685041835) (lf 12685041835)) (node (lf 123709958062288) (lf 950362887279837232) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110512261243017) (lf 3482023) (lf 127554087092280) (lf 110512261243017)) (node (lf 128104984289445) (lf 7822131139562495524888) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115624304800) (lf 1116992771199516718) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047028777) (lf 6567779555349635563528) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059469) (lf 123158389325852) (lf 9002857874867945439268) (lf 114908697059469)) (node (lf 61026184060971) (lf 1144006672784883740) (lf 61026184060971) (lf 61026184060971)) (node (lf 129755929673868) (lf 9150512907644345892928) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443662515) (lf 6125057699778824273932) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 1116999922186387510) (lf 936845484885475376) (lf 84122774184073)) (node (lf 29140480991253) (lf 864777994169073694) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 950352989795991572) (lf 1777875) (lf 1777875)) (node (lf 1040449) (lf 6936714440123032567822) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 8781587009179482718228) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 79168327237648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33538661785629) (lf 1116987273641312300) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 116011093688376) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3383707) (lf 1062977066146562152) (lf 13624270987)) (node (lf 15772000427) (lf 9150359763266782461976) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1117015860944044078) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 7231916385199915925512) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674566190327676371080) (lf 954870333990141982) (lf 9002803832771928522790) (lf 7674566190327676371080)) (node (lf 91277957943850287122137102) (lf 136347495284764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 9371954909019137376334) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 765688906225369100) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302683) (lf 1117002671837872200) (lf 8781587024572645507120) (lf 1302683)) (node (lf 93091568025198314593222676) (lf 9150404802561591132190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288981) (lf 116011094507580) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 7010609502809062080526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 1098968479770247204) (lf 9597689991)) (node (lf 1035927981128999074) (lf 7822239221555506102288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638307647519) (lf 9371765739143089799212) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 1062972121565462608) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603766799) (lf 878307490117713936) (lf 7674611236765148987428) (lf 25840603766799)) (node (lf 33538393350157) (lf 8264961083723387158552) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874249) (lf 1117002666804314164) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941677) (lf 8560226073697495678984) (lf 1941677) (lf 1941677))) (node (node (lf 117108257235077) (lf 927848737165393964) (lf 7231916403891613597738) (lf 117108257235077)) (node (lf 35737416572945) (lf 954868679756480540) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 1004417075240370184) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306077753) (lf 9002803818478277361676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521357615247) (lf 5829855753602429288464) (lf 1062952873400696888) (lf 88521357615247)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 950373881590972452) (lf 15101272217) (lf 15101272217)) (node (lf 3440925) (lf 1044923084413141012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 1098971778305130538) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 9150593946049359642640) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 7674647265562168016932) (lf 9346855575561)) (node (lf 97318390243469) (lf 86864505847836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 9150449851752004452406) (lf 1695947) (lf 1695947)) (node (lf 7449976881) (lf 666609714423037964) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546515) (lf 123158389325870) (lf 8707709972986590625834) (lf 10671546515)) (node (lf 30240126951443) (lf 1117015860944044060) (lf 30240126951443) (lf 30240126951443)) (node (lf 102762974726246480931749908) (lf 950367282910494732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16376496316) (lf 7674728317161321299980) (lf 16376496316) (lf 16376496316))) (node (node (lf 123708011454623) (lf 927820693310242832) (lf 8781713131959281877052) (lf 123708011454623)) (node (lf 66524816023605) (lf 927833887449923624) (lf 66524816023605) (lf 66524816023605)) (node (lf 122059885199514) (lf 1004399485335765034) (lf 122059885199514) (lf 122059885199514)) (node (lf 3211559) (lf 765693304271880212) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 855765297222058004) (lf 1335443)) (node (lf 29140078370853) (lf 9150341744470226436112) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819259547) (lf 9150539916047970631720) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976446263456) (lf 1004417077924724784) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793297612932) (lf 3277173) (lf 936852087324147772) (lf 7379454317793297612932)) (node (lf 1044931881915957412) (lf 756688303771942936) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1614019) (lf 954868679756480558) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 6936723444023752441864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97317584773263) (lf 139651063988252) (lf 9002947946860493013028) (lf 97317584773263)) (node (lf 34637770743847) (lf 864785690750451740) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 9371900858127027437632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 738667308461096972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119307817394313) (lf 927848738507571264) (lf 1098975073886732336) (lf 119307817394313)) (node (lf 33538930286613) (lf 1116979577059917854) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777815) (lf 950362885400789012) (lf 1777815) (lf 1777815)) (node (lf 8120967233) (lf 8781397854696597929998) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8781713109969049321492) (lf 11074084997)) (node (lf 30239724216359) (lf 1008885487811018768) (lf 30239724216359) (lf 30239724216359)) (node (lf 1423172670715166748) (lf 900814488306352172) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1925315) (lf 129757338239032) (lf 1925315) (lf 1925315))) (node (node (lf 15944059559947) (lf 89619861569552) (lf 6272640672762163413028) (lf 15944059559947)) (node (lf 33538393350187) (lf 1008889885857529880) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512007) (lf 900819985864507444) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 7674647250169005228040) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1044926379994841126) (lf 1204243)) (node (lf 3288719405) (lf 113254932578332) (lf 3288719405) (lf 3288719405)) (node (lf 6510223439) (lf 9372062998708729348180) (lf 6510223439) (lf 6510223439)) (node (lf 17114800375) (lf 7674611223571009454092) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478020865789331144716) (lf 1117005970372755534) (lf 1071954575231483954) (lf 10478020865789331144716)) (node (lf 65425170178103) (lf 7822284265248361283614) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510288969) (lf 134154579869812) (lf 6510288969) (lf 6510288969)) (node (lf 3408145) (lf 8781496933888400261134) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 846768000148668454) (lf 10134610055)) (node (lf 1384489) (lf 7379562399781945344016) (lf 1384489) (lf 1384489)) (node (lf 11732696719620923899950) (lf 8265006130714777223212) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6778560549) (lf 6051162634893771505672) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365067) (lf 1144021517400522768) (lf 9002776810074652622884) (lf 87420906365067)) (node (lf 59927477723173) (lf 7822284261949826400280) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 1117005965339246644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449731119) (lf 720654015100207116) (lf 7449731119) (lf 7449731119))) (node (node (lf 954846693886673028) (lf 1008913530458210348) (lf 9002803834970951778346) (lf 954846693886673028)) (node (lf 91880723694654925561987088) (lf 927851479636181020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 116009215295500) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641238745) (lf 9002812825677532119052) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014032031887) (lf 7379382255796850196496) (lf 1062977062656868408) (lf 105014032031887)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1071972720797663268) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 6272631656766815633428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014209028) (lf 3178857) (lf 1044931881311469616) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 774702701744455704) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592313) (lf 9371954890327439704108) (lf 4362592313) (lf 4362592313)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 107212987154460) (lf 846766893926121508) (lf 44531361898505)) (node (lf 103915460010125) (lf 900806791724777500) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513099) (lf 9150539923744552026166) (lf 15906513099) (lf 15906513099)) (node (lf 909361) (lf 8707529812508821061644) (lf 909361) (lf 909361))) (node (node (lf 12282159239) (lf 105564055535668) (lf 8560172049193664806954) (lf 12282159239)) (node (lf 92487031301390908245950482) (lf 774706000413687838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 972894631594852500) (lf 1071979316256817164) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523735103) (lf 9003074034455920082956) (lf 8523735103) (lf 8523735103))) (node (node (lf 123708011454609) (lf 1143993478645252112) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737953443865) (lf 900812289283096616) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 1004406082405629994) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 8781415872393642328084) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p35882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ae416b92648c97085433887170476002c1c3443f890e10fa21ec43d24ba3b0a156c64b055a39a435b83031db14976064839f1d960c0490e8ed8a4871c1476b521d8e123ae221ecec3073e0e9c765843d1db9192e05382c1055510f60648eb9042a19c411d80451cd210441608ed306263b0c23e84451859032610a80c91d86192c73f843d071a498c1cf83a724ba3afc7568ecb1dba097c14482970e2e08443388ea11dae08ec33b800b008a0e1c734841107723b4c90e824924861fdc92fc8b10ff910f621e828924b9221e144821524be08dc315862d110d497e003800904b218d415c525d819249a476a8215046a49ac11944f390161e9441e84ac88f31afc15c443d8c9639fc0648ec3042a3a84107843d1dba19c42798ed3077a11e476582350476097c14b80451dae39a433b921d04921fdc3d387fd101a490c756925f249305041bd5243814e0acc35b876f1db1487618f92431d5911e60648ea109e611e4756864b1cfe487473481bd2492032421e8edd0ce20854004823aa4930854769924305721afc76c82e31631490e196832b24b94876064843d1dba47e63388821842a208223cc0c91d8613cc76984791d4210f476e8671041e192c73f8215063e210c21cc1bd014e0b2c21c82ab24da209244dc215047513ce21e8edd09e619c40648215047601143d5c04d0a3113ce21e8edd09e61dbc76544f3887a3b7433880c9042a35546ab84f30f563ab416588439cd22086022823a89e703242179249042a35546ab84f31d5a1eae35f82b90d97108492144f3a4ce3a8406486cb1ce60c84616443d9d42192c73f80c9042a13cc21e8ed7052e199c93482371daa00942b7921c887b3b0c8fc8ebf077a3b4c2088ec30eae193c3258e7f04e219dc410869b0992226c392889f0f56210c44e87a9104e192c73f843d1daa127401b84ac887b192c73f8701087a3b6244dc56d0ade3b5444cc49f009a19cc25a482181923b0c3ab864f0c9639fc10a88810f4e226c4108724887b3b2c2878e69037a492421e44f38c9639fc064821509e620862b78ed5009a19cc11d44f39d4249bc14b8ed701923b0c3ab864f04be083c44c87a50fea13cc02a8e7324e220843d3889b0e4949c6761840908ee1b2e3658e8c8b07173c2c148998c9e2264392526f8c9639fc06492691daa15bc01b921ca4db22bc3fd521d8cb6127476187550e4a227c3d58843095947e6107864b1cfe032476181410e260eec1bf880b0f4a22648fc92691daa196c2b787550e4547e60648ec30776083c389864b1cfe05041bf880d0f4e1fdc40587a5103e097c14b8ed70eae13cc20480551d1a11dc73986cb823e0dba325c0c9042a01243258ed90cda08ea325c6cb1cd201240648ec3042a355411d82330c96199c339867105123b5c76e8ea123f23ab4936838f1d7e051c0b081590ba24872936cedd0eae097c93680d302523a32936c677003202ac73992550fea1e9444c81610ada1c928fcc0c9042a47e4365888b9cd202bc15c488980060dfa443c2590f73004415c46cb817a1b2402480c9042a08ec33985188563167c1ee40c9842a0aec17c82f505ee0b9c76c8ecb1cd23ab435b80a70f72221c76a867304720a2414b8ea11d863b5c0648e7f05620584326856d0af63b741d087570e4a22743d488890d950ac6108813f028e3afc1dd82b10ffe22841c4880f06f5032676b864d1cd23b2c01781bd014e1adc15d86cb0192222c3ddc86f0f7521064508840910f0bdc17c8ed90cae0b9c75686b7057649b43d288870d9549b676c8e69014e1adc108926c8f73029c35b8211057600940248e7f037a03243dc87a524db1fec158526b809239fc0228e69004a002424e82150c5a192c33686711db23b742b784ad10821ea444482b91d5a1adc16786caa4d308540268673046d499e2488e8ca4c7498c73f9261a4c23b0a932c4171d9549861cf838d24c1498e024823b0ce23b0c76e83a1071e4986765925f882e3afa92ece731db6496e05a92598d860ae292bc5cb0c31495610880550642092a929c7bd24a322dc3ee524f8cfa4822078c5950fc222a443540ef81de0044078524d8e2e1cca925c78f1a21492676584851d85491e029867704954916152829d0cce1aa2921c0bb0bed49062cc8597016602dc2fb523f912e213a359cea11d720c4475646b18d6618ac358523d8c0e48ee2ea861aa473181c2a784f70a6148de05782e901a548d636186eaa46748bc3735231836a008a279c677049913b6279859b09d948be36085f6a45b176c0d2522b8bb6069a914c873244f22cc42f52258bfa15c40e0922390c222a43eb52218bf60704309921f8faa22cc439521d842a08ec0b086710af9486e10a8217054548662e986070aa6185a90bc609097613dc2a685308ddf181c2ac86168ddb1bbc31a86eca42b1f7445b87c6a42717740d352118d8a17da0d4c41b0bed06860d4859f0341483e1b3823700120ae2906c177036607aa905c44b068e4652904c6630d51481e36686d30c91481630281ad0bbd480e36786d50c9148060db81e48bbf11348fe45878ac6161c2ef8572a3ff48048ff8cf707c6333a900cae315b20f7c56751ff87ea0fa466151fd82d6073a8fdcedb1db21bdc75c40b1815a02c42fb51f98c8218b4792c04904753a6e0a383869ccf3a6c018802b1ccd3a6e79280271d35) (ReplayFast.packedGroup 6 0x6ec0dc8022845f018412e402f847603243598ea11d5a0844019825f1d860a9433382ed05563afc1dd82490fee1e9c3fe880d0c4608ec7568211005e08bc10a83811cfe05041bf8627055e029c42142ab85da3b0c11d80c90d663a8475682110066097c1558ed3077a09243fb87a70ffa0ab441342ab904e0aac76d80c90dfe3ae2155c03305da032411d86b31d423ab4108825f05560ee412487f70f4e1ff415642ab819208ec3598ead04220ab401980c9054a19f41768ec3055608ec3598ea11d5a00bc12f822f1d7208543fd87fd0f4a1e9c40387f724aa39cc9378ecb09060d7c07a847c85db0324761823b0d663a8475c882708120ee41dd8ebf0c461fec3d2880708be120c1768eca8c4708ec75682110559117e7618ea108120ef476983bb1d7e0ee401988270cf23b6c33a82ab04760324359802f04be08bc75c821506be03d423e8e7301f2117a23ecc85113a004c23180e88813209c064823b1d5a3ae420480a708bf39a4181926c881300cc75086231d8608ec06486b31d5a0844017825f055e1fec3fe87a50f4e201c3fb8247009e0154739845f08123b4a22fc2ab04760324359802f0066097c1178eb9190612241af8c8501ea119c0744409847603243598ead042200cc12f802f0c460abc3fe87a710561fec3d2881f1d8608bc75c847d08121e3c22f46b78cce226a176c0c91d4208bc75c844308223b4c761847d077a32f2155cec30066209c052823b01921acc7508ead042200bc12f822f1d720aac75f83bb19060bb476583011db21adc15787fd0ffe1e9c3d487f7101e0924123862511110bb62178483190a118421242ab904e08ec06486b3045e3ae44508d571d96120c64280a5047603243598ead042200bc15587fb0f4a20941764d578066029411d80c90d663a847568211005e097c1808ed90d6e0abc3fe87a70fee09241de84111da52286413823b01921acc75086750cf23b6c938823b045e032475c8215085e120c4508c849aab11a437448a1803206ec2148461113b11941c3888b8c7a1ba2413c23b01921acc017822f18511e8e3d180049017018415c863504b90bb6017822f088a10ec765423b85da032410a823b05721afc36191fa847708ec176c2ed05e21dd21bec20f07760df211dc009015e49aa0f0c8a1104d06a60f080e8805f032475c802f0cda3b641618ead0c5a0aec10a82db111500be15d80c91d7208540178ecb05ae0afc16c8e691d5a3b640578478805f0aec0648eb9070239fc11d802f006e39a476a850f1db20b0c7568d551aae06a211dc2bb01923ae410a823b1db20b6c42141a98a0a06a211dc2bb042a08ec42147b1893a196c2b784ac84770aec1c08e7f04761dbc76e4381842a3c9211dc2bb042a0e0411d44f38a0617da1c0c0c91d720b04756822f009a497476a8ebf093a196c2b782130e26050427983808067085401982bb046a00cc0648eb90cda3b6416d82d91cd21fd47654725915e202a206c191056f1ec43e840339d860adc76e80330cb6493c76a42b580c616ca019c0330cda085411c840d1cd2032475c82b51d96120c15b8edd045e01340248ed51cfe06f42b78441104e1ea444e87550e49487603385b28067493c0648eb9056a3b2c24182b71dba3b64921840d1cd208bc10a8ed5006639fc0248238913f19f43564841911a227a019c033093a19540de856f088212b44208826881b0854022840d0606490c11c440d81923ae410a840d046d1c8e1f88722856b493c15a866d0a321fd610a804505fe08ca15ac2b71dba493c76a865b093a085411a823905da0bfc180802500923ab415a8e691db239fc10880a70d6e15bc15784ad0ff622bc41e47ab80c2096215bc2b708720bbc33882f1042a1eac11c44398ce20c4e10a8234856f19c410a8235056e487215acead01923ae43598315056a018473942b7860639a41808ecb1d5a0844338822f01923ae410a8239000e012473f82b5090e10e215acead01923ae410a86b3062e09643448eda845f08bc1894253915e1fd2117c21104263ab475f92631d86498411782ed1d960e7c1d08e7f1dba1c5c15a82b7083a108c12952619d86084c75f82111d5a08549308e7f009208ec3388edd082e0e84765526384223ab410a921d0cda0bc411a43138626085490e866d046a08e418080491d96498c73f52439db2032475c86672485493e10a804d0ce608e2189c3131d7e3b0c1c4924f24e33b2c937c301243949ae10a823b0ce619b428c524f842a0e341c78e7f1dba0124338823a887f14ac2fb443d8942018c2968687098d0c4e0648eb9042a10f473f8049062608ec206c6670cda3b5c3828ed886273b0c21e8e7f042a0c4c74d87171dba0e842238eca862749ac756822f057610f473f81470092097c0648eb907720c4c15687fb0f4a201c40f8825107a487418083031d9639a41d084831dba0d7c21f874f081a060c0ac44a78d7a17da21fc0c91d7249342b6857b087e3b54061849d0e1a1bfc2538ed71db61324927526d8e123b6290eced901924872156c2bb01920ab475c43139d5a3ae43598313079a3b4a935c43d1cfe0bb4765822f083a108c15a82b704a61c5c76e83a11d85094e10a8e9b028e01246aa8d5704a6499e25185f684a7192401182530c92008c3a6926582fe0f7221ec43d24c23ab2931c39f1d8549760228e690192)) (q (ReplayFast.packedGroup 6 0x30b439d8459047e4b7a971c23f068644c282dc60d03c6416c970c06104a94b7e0b485c325bb0f2c40c88b70f8e4b6e0c6925b829a30f25f9c23f07952fa644b8804953b1d2c239878690c32a744308bf317de2fa25f8c46f036e4b6492d842890c321843c78bf0a5b318340be81b703d54b5e34984dca5ab13dc2fb43d782a617f438f8f2487ab0f542d883d6a5a717f40a792d182ce498a967c74b24f54b360ba85d103454b2e0a98572a4e7183493952c9a4c61f2438e88b30faa4a5c0e152c78c0e157430e52c18a4e03ba95ec60717cd4a9e049922aa50b489c4525243811602040114bef8c161d2c234878697db22dc40c4be78bae186a434c8b710d216525f1c7450e9219225bec5d10b012c2e1c8904a907320ec41c48bb9176216644b8858953b2f9c5858bed17d2490c5be92a717de07f454e886117e20fc42e4816b035a18145f14be580de06425f1cbe5031a1f1c45b87dd23fa115c5f14be5829a2f92921c86117e207dc3cd8bee97d32fa4430879d17e12fb65858be710c22fc49428b7d02d64af49608be924862fbc2eb85cb153a2fb4962c3f1029e17f493192c38e3a4aba921d2c117d216742cc886117e21e449218bf2a58316d40b5886117e20fac90287dd116e1f1c3cf8bef0bae172c54e8bed257f053c0c652bda54e2fbc95dc6070c354a9e430879b17e14a16585886117e22f9c953928517de175c2e58a9d17da05a41f885fd029e498c38f8be4a50b16744308bf1250a1e449418bf2a54f4aec95e8bf308d618349538786a577183494292baa57b18343ca92bb8c362fba95cc60d08e2480295bc0e7242d4ad62b485f6a5671a0c35652b18162008a944c7430ec921864309289255f11143b952ad8b22062a955c06f031508d63338234a54b183495252a98366008a953c5a90b624a9623192008fcf20ec3f352a3a11e429c1d2904ca543157430c528997d24a243cb8bf2a53f22a440d529d90ea4a6e45487caa5331d0439e8648a52f10bc3b952958b2a1f1c45b8868a507182c941526fa4de1f7238dc5690e35160e2b28582a5270ca48d5478d8c1611c43c652918aca1602947c4af0af94a362a884f70a254a2e2b2857ca513218439f87650e7e182c43085dd0b9e175454e8bed17de17e42ff87730f0e10bc2248b0b029e48542388b7ca50f070c940cea10f9148560d681671aae073a051d2150319028605080070145496633e89478cc21ab24a2c6910ed121864308bf325022fbc2ea873f0c1649644a289470eea1e1435d8ed30cfa1da2940d281250b1e845f4528388d61e1a940c86124ae2fca93fc14f1e4b158c792527d8e7e49ee3058786a4f317740d152758b6e158c0b38151039e47ec2b9526f916e21c292ec7350ed13b5e2ee8ed697d706d406f81e290c32f94585886117d22fac5be872f17da10cc92e4a1387ea284a931c5bd0ac6498a76ed2610ae520de43c88369427158c2de816702a206343e387c9116e22cc3ee885f039e178c2b94861961621843ca926e916b22dc45a486197d62df40d6872f17da17f42b186030e3a2f940a9879517de181c0ff81fd1dba284c54e85bd02ce15cc42f8861116622a43ef87c90fae073493a927781ee07025f5d27717d62fa40fb879517dd2fae93b860d0e5e2fb438e8beb161549de3069259128a1c9c91d8bef24ee118c3cc8be8a4ef06dc3069201084e05dc0be8386a4eb06441cf818aa4e711b40be9200a4b349643978beca4e311bc413526fa47a2fba76ecb0b24de17f42b181ad1dba15cc2de8a9d03fa48ea937c5d5029e2a740fe861aa4db217c459884aa4b3111492c4edb8bba3b6a935c8a910c1496692c8bf3161610bc5f4925d16fa18345f4925917e62c2c217926d17ce113c935526d885e2c2c92c8bf317d249745be846d02fa48042178b0b24b22fcc92e8b7d0e3a2fae5f58be4a4bb115492e4beb82a617f42b1879917de175430b81f103ea2a7450983f50b7a15cc42f88b30f92064c037855917d549ae92e8b7d24d61e645f7526b8baa17f42b1871d0c362f940f8815307be2a742de816924c715cc0c6926190be22cc3e4525d8c0617f42b1871d035a2f940a981c30faa1f5c45988a90fbe21840e7858d0ae5496658585fd085e182c39f925717d21e1c238846f16fa2f9c739815317c9495e39f92558c16490e2328786a3f7217c45987de9e4b15cc76ec86111521f5c0e14edb83de05c40d14ed98cfa1e1276bc17503453b5606c810c9da71c9c39686489d8720dc2ef8ebf90f21f92750c8b30fa939fe3ee88b7105d39ce0d692051aaf070c450c7dd116e1f4a44ec171240122263039256908b173c3b24229807208a2421c0af24b120ae346868b0b6520a636186e8904f1d2c3c348258c8218d402d82588f9f21e43e7480f8cc21aaa406c11501a5201e33087ffa42e1aa2117c683045d1ff634486e88fdb02e42fb41e183c21fb23fdc5d90b651ee62ee81a48f5330f461d83e717c91e9e34486c30f7209723d2c6610d060a44355476b8d060a443d54763890a10ea359c88d105119d633e86e88c4f086c1e682568c471d0c2ec86a70ecd141605a82b8895b1274256447d8a0a17da22fc86f1089102628385f685db051c157c04302b10ab625f8022855712742b784aa8193012c2bd816080671d8c2ce876a805f00bc0648eb900660a343868ed68477) (q (ReplayFast.packedGroup 6 0x5ac3f0929f079544c63d088788f5b001443787aca0f319843244edd82ce06325bec56516f93ad60dd84fb0bed386e302845b23f92806305927090f3389462f440582ce101496d47c581ba30b21abc0bd03810d06302845723f9064e43083410c0e064c5c287c52476175430b8b8107e610cc43c8a0106ae1e5c5c8873f24fa1e14224846f0db2122c5bf8b83105e08fc45b8803066e036c5c3c54f1711276675087be90f314dc0fd85570abe2a4c5c48b87029a12e403985c70d2e062426e8865a47e1f323e2c34103261f12413c87910c91f4638f8b808f8b2e3c3ce8b848d7b20ec3e241938c0e21840c986bd247607c43e883ff07e62aa23e8c6bd0c0e175430b8537247607d40f8819310c21f4423692d9104e03544ec83570f2e2ae4624806d029a04345f3c18910a74a6c3e04819916e214a3e8c6bd0c0e175491d81f503e2064c43087d124fa27641ab8373103127663cb8a348fa3181c35e923b03e217540fa819310c21124238905b06d21f4440cc6ef1c351f464ec8a27144628d40b4873b226210cc51246bd8326218435e840107e6311a35ec3430d7a064c3e881f510320da475a86071466209c5f34eb590c20d5c75a4be78f2628d240cc86120b60da48ca8eb5144e112c51147d18c0e48042cf861a8d7b21840c98343036e1124238846d0d7a07d482d83690fa210bc245882f116e20645f38eb59c363ac62e986ee9c3721840508eb100da01c45574bf38076034a5f3c9d91466289c5118a350e6e05a43e547d18c0e384c2fb877509ee13fc37691970dfa467235ec86106b20dac83c4479916e223a1e4c21908f1064e30388610792318491d81f1155a064c1fc8c3c8327181c1e48c61247607c4556886103ea28a403685d512a625540db87d10d7a1dc20c4c1930b1a062235ec7650066168c3a0873d0cc217dc35e86488fa31c743978c3d18ba05342b185fd0b7a3b740c943c9836e181c4308343155a172420283c90f1e318c3c38789104e16742d885a30db2312c30b81eb0bee05a429b852701aa13d496d8c5b0fa2180428f883b10b522760fa8a288f9711645f943c986862ab420285c9089211c42368c63189630b439b8169047e4b721a1c60703e22f9a1a0d13b07920d0c3e58341188a386c93e889c9c3711c444ec79918910d061a181b70c1a10bc43083f325be227455a92eb24fa31fc97192d924e605f43a1820b01ce047c08c8c3518e20d0422986e11d6a386c8d7807325e6176463452e390c22ad4975927d18fe314c22792e2a5d71124238846d18fe314c971cc350e7605a4898c23f236e0f2c5f6882e913b4b7c1a181b70c1a05c4975889d03d607b489852e18296054c2c08c76a26321842ee817112ba0fcc30691310e864b8c1ee513198a625749709130a5d74b7c1a1847125cb1e5c63f52e390c20da482d87ab1c2620aa96fc7a106854a3e94d8832a0b70d5c1a08a228b0315942c04f9b8b1a162c1e547cb87921f2c306834308da3e6c82d8c7ca453158c2dd81530e3e17f42b9520b8aca4a3a82dc793104e31fa7cdc46d0c1a1e7c3cc882719011f2e1e48343085e21847cd905b07e6482c6298c7d156a17240a68169031a1f2c4548833236e30d2905c3f30f3e315455b85c3029a05a40c687cb115220cc61b91b78682112c2454f9b87920d0c7cd905b988e1e7c6224f9b87920d0c306886107e63e6c6298c7d20b622740f68a31186a0da4905505b88e21e4c63f4f9b8c1a3e6c44e81ed0f3e31545198369241630da7cdc4710f3e1e64640434398be0d0c238927d1c4b1e6c630434398be21846318f9b08da4b6493983430416039c08f8121185a316c37086ed068a14fc8db4343a4e605f423692d90c1a07b43c88c610bba1d0c1ec83dd082e0d0a44ac89711290d0e514895310c230b41b487ab068620ac3448e1b1bea0c9c7124f9b98c6317c61e886118960f847cd905b25ca2ab2894c59f0b621d9282dc60d113a07b40db817120b607aa82ec5fb0bfe1cbc62e85630b6e4b2c9148612a0b7312c4a992e125c53e6e61e886118960f84631873b036e11242098c2d047e3e6c96f8aac9f3741749758c610bba05c44308c4b185a08fc61e89530c1a416c0ee81ed06d24bd47cd82571056361c71283291be93e6e8948f9b065244d297ac861189630b411f83e112a644b43448256a0b717740b88861189630b411f89530c1a078c82d83690236069a82ec17110c2312c616823f187a0f844a9860d068628a40f681e301c64172979c5b30d0e48ca965c71d0e5e4b2c62e52eb8f22318a1e4d2eb079244ee5c68bf18f422e121e4c471036e109c214821b17e20f24979886118a60f9c305913b186944c64308a3106ae44c461a52f3879211c40db842704362fc4214879f10c249f462a83e70c1630dc89dc44b047e44ec3d38788879311c493e8c5f18c206dc238842704362fc4625837510c2170497983ef0e722ab40b492db0f8e22dc40c83c9047e30b25f8c74b17e21e32979c4710c1622740f681b7085205c40f580b5084e086c4308c4b10160fbc5148861185a0da41a192ed847e44b2975d2eb25da31fa978c71d0e5e312463d814d24c5417612a905ca2630da42259130a5df152c51a52ed8f42318a975c79725cd16063978580a26308fc89852e98b7a4afa971ca2910c230b41b4845925c54b9e3ca8c5ea5cb) (ReplayFast.packedGroup 6 0x284a437c3ad25e508a632f822890170864405486d8cae12b23d3c2190f4d084e1099248907709cc92341d18c0a0742123c20f048d0dfe109837e86f7084c1bd424b841e092a124c20f04910ace10882b28953127425444ab893a12aa2bac5630ae9089e10682268a3b180428e45738ac615ca2bbc5630aed075630281d4839b18140e641d38c0a074a3c0c6030f01148e30085228a431804290451b8c02146a28fc6010a3d08ae106822a844b083411248179076205a41fc8b1107d1fae45887ea9003225c40047c3912e1f0a3d7c8a90f5d21ae45488a6902722cc4094803916e200a416c82d1109211e41688468f6b21bc3da4823911a208a3d1c8af0f4518a643e86288b2b21b42ca47af90d61652002c7af00094c3e33b824d841e0932986c16b039f18140e7530b8b86184e2ff8612a417173490545df8c0a177a76cc60b1db14a8630392a08ae317742b8461b8c16186a3d8c0370f6108be10b822e8a0b086428247ab842e1eaa421c21910854c26338924c8473085411c44b5893e12d211bc215046d08ce10a823284b7085c12d425d842e097230ec6070c39185e303861684b3085c12c4257842e095a12ac21704a916162b285848aff15942bf45318c1214c230fc6070c3d131e25084c68573086415c45338c1214ca297c6090a5d14d630485348f0b182c3c247898c161e221c3c21b070d3a6e10d8e9aa60f05d490941e98c1a07a20f1c60d03c5079630681e483cf18340f3478b8c161e2a30cc5d30c314b6623692d8910f1d1438d476b842e1daa173c2e7110d4836306920ca60b1a4401941eb8c1a07aa981c4bd0b654c060e685e90a394bfe25d855509e14bf627b8514a5f71e5463152f98262028297bc16907953b663a48ed8a5eb182425d85b2a5e70e9c1d790fea5d7068c0d3815524852fae3068beaa5cf11b40be83d89c4f15bc71346198c0e156430c52cb98c61cfc3b4489d90961f240c5859102ce13745c2854911394afe38e8032a4e305d40d2523b8e3a1d928dbc0df01c6008a82dc17125713b0e9438188953b1d843b88691109f1b24388484d8c0a059c0e748378d761dd211ac215046920163cb879d19011f96454884c8fbb1f9441b848a8fb720ec3ed47a9905e122a1f3c3e7236d1e1e3eb929b031115c63a1876888f304ac28844058c1a2a721ffc0cf00450f162b185708327064c0e583c50c0e11e41ff923b0baa08042ae861687ff2184202847907fe064c1e281cb0f0e1ea42e986b1100a31ac34b836b23311ea630388610c36185c10081350262157c358879d156e31ac03986971d751e1e1ac8860880305342fe871f24c50ffe20083ff156d1bbe2fe858f829e498a23cc405078a064c430884f0b1e11e41f987a91402312223cc86108f21124228927d187111e6303923b03f6175c30b86ef20b614dc30381ad0c0a1e1c245842f08661dd46248c3f0d921cfc93886970f0a30ec36c85df0e2211e43ee47878c0e3b0c0d68605105e22dc3ee920503a203642a78786a53f01c40874ec3835a181451a8a2524fa49c41f984330892289c761848aa4033a8441851fd8d762f8a427c3c50bae181c30d81fb032610140d6860510c2163c82d8805190249c462a83e70bbe11343ee88b7105e122c2198c46900b1e74202478798ea49c4627458f8f2e10161e286070326072c430858f155a059c2028c61247617541008617187a157c1fc8c590b8e1a5c402886525b510165568167035a18140e585c9080a1f1c3e688b7112e1f7442781cf08922ab42e486950c0e20142ce87870f1e318a402caad0c0e186c30b82010a6e157c2ab8c5918b601cc3eac4b909b9163e1e28607032606b430288610faa48ec0fd8c3d14520d6c2c78c630e7e49f493887850892312c36c91fd185a1f8c11f80d7112e201419b458f8c0e175c30b86ef18b2163c2dc885f98ba15f62b2872f0afa14243b8458f8c0e48ec0fd8a290bae185c1ad8537035a01c434b885f240222dc3ee858f2512312a900c8490f7a137408684b70972035491c8c5a90bf06b4302871d0e5e31742b185fd22764b2c217885f0eea22cc36487df1096224438884dd0efe16440e7513190321ef23eac861078a318434a85d70c0e1f54631861b24e207ec62583ef10c228a41ad837323321bbc35847d58f1e31821e2c19310c244c41e287d524022ad41ff816725ce1f7445b87c7257e16d42e385bd18d24a7c63b52e7835a181490281cf18a611545008c7ea57f4afc0c68c7725c3052c2c0c5cf0b011f560c983c5226221849008c450bba06b4302843325c24b9c39792e318ee16342fe81c31ce61f5462988b314021f7c63f8455039d4b9e2ee843307e64b9c9448c52a5cf06b430285df089a1f7445b882f06b2122a971c71d0e5e31dc792c5fd1e494b7e2ee8764a5bb1cbc621529f8e5e482a900c7a1078946be3b486810b6544ee0a98f24a26f1cfc3b2481b82a6070a2c7c6051c3647f4631858b889249f21e2cc3d18be17ec0c98953226206b4302886125ce318c305873f24fa49c43c28449189630b40b591fd07c208fc3ee87e1116e22a43e387d310ba21c440d83cb078a162c2c7913b25b6184c9658aad0bba1d841b5867d0e1e095c89b519788ba30b289dc39b072a070a898c861032606b443c913118fa1004302879318fe182c9388c3518a6114411f85df0e72)))) (q (q (ReplayFast.packedGroup 6 0x1b640e9851f265321643f1532782a2498a992c4b709dd4c8e9548fb318c20614100878f0c2e318c990c59d263f11c493d531d8086034a98dc4f90a214c6694a818a913b489c44e5313836e07aa97fc01902b14b5e01d8512a5971f8442b88b6a5530614105527f97c61e12932c5cf0b021cbc0a5928b031612942c884daa16b1e54965419182d20f8c0c84c2d89f6144a43cc16907e206422cac6690ecd05fe27c85f682f305fc0bc418590f2061429b861d030a14dc43c8fb318c2499455685c910f207d45c28167163e061429b8595029e30b40c5495582ce06b40e6487992aa21e284ac87124a207324aacc5f030a255490a5087914207324aac5450a7e316462d83bf812a176435392fe830b0efc2ae818492a7172c95d47c589724b5a1dfcc5f0f360efa26cc17700450efe5568c5f0b8606141df921512a62554630927f210e21d494d84d900d6020c046811d031605940b38b8517d64aa40f144d998be49fc3e28c5d18c22ab42e18185210e21d43f284d89d1b06dc0f144d98e5e156c62c855118b612e42e784d88f8b2ab41df8e8d242a318455685c3030a421c4399227163e17ec2b9871d078a12948ee8c590aa2316c25c856310e2206492885ff077e21a43e28b85212a318c39d931aa12b1cd438e80330f0a1a7c37586bb0ee1421e98585f90afa31723e2c7c5116d15f62e7857c830b0efc30e8aad212a06149798c609d1b05a40b38c4b24e62e120c2c3bf212a061462e8e8d1faa173c397928b216a012c61e8159071e051c84352478d221d9a746cc5f0f36052c0c28c5d0b0231820c2cc5f155a170c9898185212a17e43098873244e49220c2cc5f18c2061498985f9155a170c1df92151d1a184c04a887310ea316491387e5253615cc0c5871d0b22491a0c2d31318be17e455685c3212a0efc03581850c2621c49288b1f26322e1498d83e318794c6e9398c4aa63306b444681cd017a035409b531789ee14ba98ac6df0a414c4e556814f163d4c462f4851ca60b03540e65095877e4252936d26d09b54b6e344825c8f5b48bc37547518d921de21dfc3bf0aba4b6a314c7ad0c510efe55683bf18c24bcc9828b1f0ea20efc63081f5170a2ab40b385c9185a0642982caad077e318462f92f3155a2c7c912887525361d4492d81888ea32c7c1df8c6125b607d45c292650b2b2ab40b381ad0c0a17242b185fd029e30b497483f118964c0462c9305109a1f7c3f39227078a15cc26687510b294c162249197259e318a980c5d30c2d30b60d687c724a230b296dcaad077e318496d92f387fa30f296dd2f318ba15945568b1f18be48944388819040a4b6c2c88169189618340db92d90bee035407384f50a3a316a96dcaad163e317c912887525360efc63085c925b54bee0d585f6a5e72ab458f8c5f244a21cc91383bf18c248a461e52eba4c2062a932d27518b9093e1279264a4eb172c30b52498eaa15ca257c04d0ce6226a1dfc3bf25e60efc09084af163e2ab430785c3244a081443a929b24ea49240c55275a4b62ab2912c5fb26150efe1df85cf24ea2c7c1df92eb095e2ab430785c326160814438887510324a6c93f818b0b2205a49248c4b0e86489293fcaad24b62c7a257c4af24fe4bce2ae8c5ea5c3206428d5249a4922ab293fcb1f077e12bc9708aad0b8617ec9858875253621c440c860f040a04842ad855118b2316c25c92d9189605a493f44d9a516129498284d8896f16b43b444af963e0efc975806b242a2ab42578c590b8e12da975c5cf0bf649d225bc3bf0b9e12dc93ac61718bd12de5569215077e01ac2578c590c1e4c2c1028871103212dc975816924e94bae90a83bf095e316458f860f040a12dc556930b10ea4a6c438881924b649fe0c68c3d07c649d66258743244a4b6225bc4b70972316c073903189ee14c2257c4af24410efe8188121077e2c7c5568c5d029e17f42de855d18be081498588752536062c924c16925b2312a818d031077e2c7c5568c5d029e17f42de9215261621cc43a92270fca4a6c2b9818b0e3a16440b48c4b0c463164923d30509b947762ec86a709de16b43b34c2d839e30b422b845d1896280463143bf963e2ab462e814f0bfa16f41df855d0ab6154462f820518b2316c98584b910e6489c2b9871d248e05a4625874323b9491e0a785fd0b7a4c2c43992270ae61c7443885ff0ac621a439a91dda5f6183493e876503b21dc42cb913d89fe17da1dfc3bf2063317c7d9c5d50c2d0efe0358b1f155a31740a785fd0b7a158c90a85ff0c1e4c2c102887110e621d4913929b078a12949108c59099a3ecc067811325b2312c0b492e910d20efc39d8c6308e248340ad90309f672c7c556814f0b7a17f49858873244e0f1490a806b094a488462c84d5099a21dc44a88711032183c10285190d92491c0c2816918961d0c8ee922502723ecc19c82910e2230b4197913ca48f2c7c55685fd0b7a4c2c43b889510e2206430782050bfe158c4348735244a04e419c87110f2a1b643c28c62a44b035407381dd18b630b429086d90dc21e2c63152218d4e13b290ac193163d483e01e80410afd44ee259928a942719a433587610b5a13a20bcc179004522de30093009167174497548b18bf249d2457c5fd227522a63029214914f17f493f48978ac64892446c5ff244122161b2920e8f971cec3e5487d8c0a) (ReplayFast.packedGroup 6 0x14dc2a7806f10be313a94eceb10c2e31b429b854f00de31d442fc4b9263117fe0c285ff18ee4d5463b879524ae31ea2ffc1850bfe217c5f78c59a6ae4d3c63e40bf817e12a4002c84700092e1602280d290bf17fc42f87cf170a2ad43cd8ab6970b06145c281f3253a4b8c9b6814f0bfa1e6c9ab854b12c6258462a846b24f622ac0b483ed0f1216742d6874510e621d42228861244e4a6c2b9818b0e3a01bc3bc8c6b0d76316294ec14f0bfa4a746298c7d02d2498c38f8c44a53b1e6c62a8a3302d2152c94e4b85830a080c07a8b8525e24dac9b6cc5307e231f29b5c79b18aa0f8c62352f1829e17f40c692630f8e1f2438e92511d424bc45c68c53035a0d0461a52f18f361dcc5c7842f2675202e05a880aa5df289c3118a32a5c7289c1f88a328bff1f3c2fe885f030a4dac5f787430bfe07cc233817d26e20f7411e92e3156a31fc0a793730ae621744019374a5c71e5497786128bff4dac2fe82030bfe4b8a458c461092917fe5f785fd0bfe1e5455c8b91035a059c9b6871d25e2229c62483f9085e22c4430844926dd4dae2fe937903e64dac9bd8ab518a6053c0b492c324c60f8c622537d8cc21de29bdc5fd0f2a28d455c8c570a96053c0b488ab10e621d4913929b0ae64ba40c5871d07da01bc01988610d4e31b29bcc5fd040603d4957871d26f22ad46298c45029e2e149b053798f2a4de492b8ab8a6f31e542fe814f170a498c92b8c4907c6315a247d27d091e1dca9bbc54518d94dd622281b725b2125421480d506720aa461a86dd06654dce0be874308ce4dcc1ee53718bfa21cc913937526e21c749bb8572a6e305f43a1846726e20f729bbc15315514dd6439922702fa1d0c23383dd0bfa053c2b993738e3a4dc60198467088a4b643b58494a5c72ad45c6814f035a059c9b6871d25c6498c622842f07f22184230936f86ce12529b6c74300661d942cf85d9088a11843bc849507ba19841b392b2a6d711ac93e5369869604329b3c6c305714d9609a8512a6c74ca4290536187c6498a94ec18d253a22aa9aed29b03154d460a8933387c60632590c0af0571132e265875a94ff11749a848ab8bf2184a3e7c185266607fc4f58a7f164a16f49ae8b291d622c8403786930f9e4d8458e47cf87e21ce443c87cf11564b0c3ad536197de4d7e3c78b2aa6bb16f40fb8af502ce07fc4f58fb30a6e2c6c0a88eb1164201bc0c587c70a9e494440c88b716454d6e39f927d0f0a123c89b87690eea1cb4393867d18b94d663ca8b2aa6af1e6c3ca8c80a6ab1e6c63c535388ae4d4606b81d2a69f1e3c63f5333830a2c9c3cd87951656495c5944c5998b21a9635086a50c91465e3ba866924f647f43c44c638cd21cca630c66918bb1aec3244aad81b22ab428f4c5b8d4e1da262cc06b030e3172625c0d903992e160b48167144e07cc5c1485f90be2acc2e18c7690bf16f42db8ab489bf211c3f9418589be06142eb885f25752c7e37286e30c9128a639c83e50eb5217e0c284df163e07c45c281ad0c0a07ec51485d71d62185c62c85370a9e316c25c80d910be31842e2878f18c64d1c39a874b269e312a42fc18509be2c7c0f88b8503f628a42eb86170a9e316c06c8eb118b212e429b81ad2666148442d87e710be07448cb8c62a69f05ac96581cd0f5e1f8c2f288590a394d1e3c2927b0db211249a38520a69b06b470d534b835a073a9a4c4c70b654d1e42d87e703a142d685a81cca68b13e4363534380a200121abc1ad06ad4d0605580d2a67f05d40d3533da40e1dc299dc1ad03854ce604281730f71068e2d881a2a66f011c33784b49c4b12d4335851498bf018412e48b7897222da26fcc5f09be389261ed26f0c25137e62f879518c606142ee84df18b2151461e8b1ea66b02440d053338db21b6c63193238e7e1e1292dc091034d41761c2871a987b44dc82e8c3c8d471a8c32452498b62069a62ecc5d0789485642c8876a3bb15cc91388730c2542d62c8851c98bb129427744df98be2c7c0c98e25030a176c26f4aad8bd2073242fd27d0892074c0b58a011895137e35390b4830b137c42f818514522ab42a4861918b12ab626f885f12a6217c26f923d18c24ccc556818514522c7c62e91dd18b201bc349861d0a9e316c25c84dd1096214491382b72491477642f861909bf317c71284df18ba2ab458f81851452317c2a5922510ea170c397920b18b201bc991462382d20fc497444df98be38945568c5f0b862c7c0a785fb030a28a42a5922510e6489c1e284a50ae61c7443a929b0fca137c556921523ba188c0358c4b02d2062a26fcc5900de137c348925aa667217c55685c30b92317c91e8c60a6471f9494d9264a633059c06c818b25e74a6c96552ad8972036495692caa5d74bac2b952ad8fca137226fc4df09ba15bc95652bf8082026a954c0d503d5496e55685bd24d64afc2b9485fa6464aa429b818514522ab42ac854f18b2316c03785c70972217c630869309ba214415b8b1f24b64bcc0c45249829e17f444ed2490311217e99192a90c2a217c55692a9163e496c991855918b2153c62d84b90c02171c0c28a2900de158c44e87350e86312c0b49318913b4aa458f85fd155a496c991855918b20614514806f0c2a2272998c05701354cbe0b388b781b222da996c01302b122762e387650ed21c74348889d0ae54cae93d87850892)) (q (ReplayFast.packedGroup 6 0xb1c7ad53cfa19e43d41658f1ca7974f2c88782c71ed54f3615d836ca7970b2c1628f26a79345cc79f82dd21ad4e9e9e493a71e720b2479053a7859e4e9a9e4cf6f22260b1c8bb53c7a78e0b2c16e90daa78f3d0c1628f2aa78b11dc1b281f9091d4f0e08a812d0a614f06133826d21c94efe0eb80b301d14ef63368236a777149c37551dd8b6e47729dcc7591ec14ede3ac9168a76b1af443d41638b6e058a9d9c44508494ec62228494a75f153c30b53ad83fa4aea9cec71f27394eae62686aaa7533c1c1628f02a74f0b8486951fd808a08ca631c44524f616743c4927d18c61dd489d91fca74b11143c48427084a06ec9b353a3857a0b0c16090f3237a2edc7ac53a181624c7289dc73122754e7e3e48ea1037d487e90f81c4a73b48a40a98867102e0eda9cdcf2f224e0b6c8784085811e0214011539985923f629cbc29504654e569ca939705920b1c7ae5397a1f20b3c78e5395a2ca433c1708f34a7234e449ca918d057a43e29cac2c3059243829c9c01902c14e468b2914f05aa433a0f3c0b103ce034a8e6d1cd272243f41d38fe2a7230e941d1901aa39b470480983af21e546ee9c891cd0eaa46ea9c8c7590ea647022ddd3911e3a0af47a443d78b760f5a9c8c2c7058243829c7cf35229e0b4c867538d8cda0c4a62fc04302c107263448c5e837f06fc2f181c88a3f147c2f08612a71701242c25389809201342bf53878c7218fc3755385811a0a84022813ca707112436c87888bcb179428d53818436086421252318fc621643f0860501b212e43d785e50a3907a62e5928b03d24a428dbc1b7040507a6025815883cf010c023857e83cb07948db817b83ca07a40f3817b2461020e046808300452ede0228bb6a6ff02ac076537d88c64dee0db8426a6f306dc0f353758b3e16bc27753738e92130e3a2920681cb130c0728530a6e30b5486a536f8c7a1cca8afd36f22be0e5c1c9904ca6df3f3484283a92091313e0228c4e83cb06cc0bb81e489bf137c254536d88c6079a9b5c17725494d8621b8fd081871b5c3ba40bf818602fa9adc7b511054d5e0d985f6a6ab1e3c53c534f8f1e2d12999c1b9070d2aae0b48aaa98c749ec3a2877318c61dd226cc17b09b1028e0a785bd035a028a978c16b0972115c94252ef8b76171457352e38dc23e4a96ec78f15214b460b4816715f54a0e95d859d25054b263498cd88b1f17f40b4858ea58b06b4426529d8b9201bc43c528581ba4d8c0ea515f9fa20e447e240a382d6028c9864ec389723b0a4acc57312b20ec27abcf57058e457a931d263253a4a148a982dd1e654a7615e82d305a23ce2942c2c5058e3d32931d26321ca3c6c16590cca4c7498c78c82d721a549de15e82d505a245da937c2c5059246a2931c2c1057e3c828fdc2bd05a63d1a8cbc143030122b662686a9114b18dc39948a380921d6e338889a899f17e496844cb8ac6132c42e8867244e21a415b88a5031e133c3ad458782ce028c42645758f1e2bba265c5630b0e15d4451818f0f8e0adc43488ad0995228e26684d510d2228c3ad4ec380de4c62633c6810cfe16ca628c5f90ae5313e5db877488831104559cab30f2a33b2626c66326f91106675878f19d1078611381e108812ede336830311352e1e07381e295671e6c3c78cea956305a40c64aaf80120ae2555c167176d289e17983c892b70f2c197878092b3209c40a48b1888a22c2473c14d2665058e93788aa82bb058c005815c8f9f485429045ff8d060972247c7cf030a17fc0ff81f7091e2acc5178b8b035a059c4ac8c5117de31ec758878f18ce31e42e3854900de17543a188e70ed24b74348814d03161f1c3e69251112a2134224877f088a12543ba8339109d25660fb8b8b03fe28bc7588c670b8e01bc4ac8c7b269a1f8494d8191188525664ac895b11d311142329197255d1f46004809a891f06142ff81f703fe1f3c3e8848f0f1e23a45498ab7035a17547d987430ed2239c348871d1552289c2dc8eb1155d289e0a985370bfa22bc2b9842f10c622542308775092a1b2419c87110a9e1b6c55848e98bfa053c2de88e9171e17547d987430ed2239c29b86910e3a15cc4318895088a11843ba84950d920ce438886db170d23a647492c3119523a60d685bd029e17f451988e70e3a15cc42e9251109a1174511448f8fa22fbc0fb81ff157228d45c888cb091e320438f8c4891cf175494448cb82ce06b42de814f0bfa4bac2b9885d10ce49443ed92770399217e148836c8fa3158c0fb87d115562a4c0b5860510be2ae439d934d0fc23ac43c78aaf156e16e47d987af0972153c558485f8fa22aac47488e7189e2adc2dd8eb1155e1a4c55492290e3e4a1451447d18bfa07dc0ff814f0fa21e3c42f929d1705217e2de814f1196289c62a85d510bd232e0d685bd029e17f422d8e1b11521f7c21792270ae61c743b947d1829e17f40fb88cb1242248c5c18b9102d2313c5c783f10fa2498a465c5bd029e17f40ff81ad02ce232c3a792c9258a47ec626806f25d61c743aa8773085e3b0a962c16725894b260a785fd25c64b24977529d82d24abc5c0871d26c147ee2e9885e9197059c2de814f0bfa232c2478eb118d601bc96192ea891f059c0d685bd029e17f42ea929d24fa123c224871d119b073c8fd8572919707fc46588cd146628d4627c5d526b5217e7588617189a) (q (ReplayFast.packedGroup 6 0x69c5f59242a8c3159c25085dd0e7e16caa2fc59d07b5517604886aca8b716a42fb54598b964a2aa2bc49f094218e431885d30abe13a427580950d55487e2ad921e832f065c2d95455a39a409c1c58feea8a716ac0d354518dd214d29e5c295046d4dd69ba922aa7934f2c9e4544f843a4e9c16f93c6a89b10842fb544b8eb24362a24d44722d60b548a85447857a0b248cd54298b7222ba466c5fd11994d963a59364a43f127c25080930bb613aa4dcc9b90f3e1e644e949b9935e1e444d949779e963d8c1618f36915717e490f88aa922f0a5ca1441db83b61e543d08649288225dc48b89b8a7b317742b384a10e864d960ba85b2937313f43ca849f001e00844e9898d123e4f6c2fd89cb02c2054c4dc91dd0dfa1ba47ed49b9931a11147e883a11f9d245e3248977093e13f44e9898d123e4f6c2fd89cb02a6245c96191dc922f127c25184a10a6e15142a589b9122e237a4cac46b18c525de24f8567094226bc4d989810c161cfc93e93db0892268c2db85f912ee17742d9816502e224bc89b871d119a24320b1c163039d23360a981ad119925de24f93db134649f44c088ef12ee28044c8497788920f8c48680a308e224ba48bc5d9274a13aa47cc4050409076e3249441139a25dc4c388f913561e5c4e8860b0e7e49f49b2849f27b627142b384a10bba16cc0ed8175127e265448b91bf886646fa9b2c4710409368624f93da91f31924a2089cd12ee368447c8987093e003c251856700424f6c22289c502be05449ec88b1288a36742fb91b702524d929ecc98711f226541f192c327b136864c3849f001e159c01084a103de245c49f81ad24ae27449ed8445138a05840a985fd1b4226549a687df1d42070c21b80c312bd368622285dd0e8622c40ba94450b6636766ca8da1073a36728e1c5d918b525de3249441139a25dc4d5879713a2470c24f93db1356261c4e2800f0042245c0b0815308663f428e1c49f27b6271493e89ab085e28042388995130e24fc48b91bf82a617f473951078bba44da4bbc64912ee261a87dc2f90ef125dea21864928822734007944524ae111424b89d10042005c23089770dd209744ca83870dba441c87d91bf073a470aa22c89b06c208e2883c9d112ee1ba436e944507120e448835445a3b20eec8a55443888a126aa20c79b0f3a26ac3c789d109fb119463140e181c213f4298543f8af612d2351c69f0d45229e2de88a6a87b175c30d4a2da87a30c406b8a2ca87b037406c8a2298e31824303860d171a31c406e8c34a85f02d49b34e23a846388c41d8e4d9c9a50bc6ff82d11b8950be15f942e9c9b38646e482c51bed388e726943d05a20b7c711543d9b920b646ee543b9a3e346c3c88d1ca87319c43bb5437858e35caa1ac007001203caa19c29b06d9360e6c187950f1e32da6f0c6830512199c11b800704b135fe6bf82dd1bc1289e3708d16910b086433686bf110920ee0578a26841f083c41d54318c6a0ae2a17c2bd1ba950b63cc89c09c9b393470c82d51ba94ef602293bca85704a410354298cce382e02282369afb382c6b382c91af9382e16382e11c1538fe6b18dc5059e377270ace1505b638faa13c11f01dd50963418256a847508c6b58d7305a2358aa11d4231b920b5c6ea542385a60b7470c54218cce0a6401f82369c970a4c725541f8fe21ed403a541d8c12181c273811d0ac1506e273809ca8332d645ad879116b9505e1f680a2a827081c09281a484b71a0c12d4e4b8d06016c12d4e398fca1f526c7cca1194a1e446514d898d12095a6c1ccbb0f3632e26a2c25f1b12360c13e827b1b1e50446a24ded9c32392ca098e389bd7018412a4dc18232126a6a7cc9d01b228ea6a6cdd51c3209846f84d499bb635246a78e1504c609ec6a64d499bb6097c6e48dd104d20a046e094111a91353e12f826104ea09dc6f694111a9d353612f8ddb1bd650446a6541580b60962a09c2691be1392e12f8e191c720a041418d531c96504602d94098d0609625fbc6090c162fdc5fe86090c1650225fbc6dd0db62fdaa04c6df2811503e07b805100e9503612993faa81719743898720a8131b7460d54078c0e1834103540584b2005c324540396261e6458b53f980a64fe2a00c68904b14ffe029824ca7fb182430586eca7f7015419793f98cf2092a9fbc091054d4fd65d08caf01b2290a9f9c1ad0bf60702455c5b711554fc634487aa9c7700c41124ddb9bb638ec70a82791ba14fbe2ee87689c430e7c1d191169bb7376c710827d1b91376e13a82831bb54fb62ec85dd013d465e0cb9196a7d7019c0308530a7d31afc1758504a7771aec34493baa7cf01e49f2c8470f6d404e9f29013075243ca9f2c39307223f929f1c5d703f64a821e9c5b10f0a49ec34483d304b94f8638b8386a7bf0e8c1c690e0a7bb4f741d1838d21f14f76882839723790f3e0a483cf070d4f6e2e7872f25154f562728665008212d22cac6610b294ece7a690e505c246a29d2c1250262144a631c4450eea182c9ea8c63094649ec2d185f70dae4ecc21193a4a7b3265447c89170b1e27129d9d3d518c649ec010874517de0e1c9d953d7801a006c06953d5888a4e02588c69516214f4e3498b1097ff1a4c5ff53d1a7a245d488882bd234d4f469e882bf05a243629e8d0eb058a456a9e7c6d30ee9458e9e793d122c60b7479a53d1858a) (ReplayFast.packedGroup 6 0x15ac2b28160ab33014401380f700f1083e3289599041d56b60818e88ab5748a40a988670fb606faab1c0570136002407653b3a766558aad4c58d0b221372ad3c1b70f1a50bc2145283a5061e3c61c51dba3b61e3c61b51db830a175495d81fd2ae6123a8e0d1db21fa47141ce91c0a3b7569c88b838b23b5569e1c483912211557e10a955f2889569611f8336ab471afc21455a1807e5112acfd0e3220609b48614fe59fca0e6c88453b3ab3e4ecc16882d31edd4eceacf8f5505ba4ecaacfc2df05c20b547a65563ab3e558c78d82e32765558e16c9562ab3f43b479582d722254d264159348ab3b11dc1f591feab37053445450b59032494485a5405828a05629b4c54926d122ee07394048a47074c0e885910b2617a42f5852311761e02accc7f7107e12a2acbc0270c9a565626a84a8ab270bc4a43559181ea54ec2a48d0cab1f407481383ab1fc9563639792aeab171b1415c5589829e161aac3c44918c630e2ac2c14f1151560e3ca8d1eab031e5467c557f931e55f60ba874328bd55ee1ef848a8bc7074c0e8858d0bc52ab640c92511559147e3f1851f10b2162429055798d461da2a02c1f52809284e2ec8a1298a316dc628505d8e8e4172265c5c70995079e2b281e6a46314f491848b78a7a22da975c5bd25d50ac61588768aaef0d5408655758e5e482aab9c5cf0e5e4a2225bc59b096d55c63d08a66aadf1e843ca8a68aadb1e8468b551f8c16547a656c0d901ae32b2ab5c44d08a2325aab4c44d08aa3402ab3d54f084d54761f1951caacb05442fc556385b63c82ab0c7410ed135fe6bf8e50aabf003c324555d8d460a9a60bca1b00de305aaadc6670701556634e8768aaaf228ca4f8776aaab10441ee44b38eb612cc44d555387060f62aa8c4a3093e145aaa7c56b0ad20e1aaa6c6a3054954fe06e953eaa971e5466855498f2a349290ad2150a39551e29f80dd0dbe147c0e95545a42e3322a8dc5452a35550e2a88138a623206492880d903a607442c89310aa83059c0e954c9a9922b1c1f28ad2a99b035ca66547b8aaa51eaa9fc45103a554f63698b1ea4cf159c933553b8a8a152c52f55398d0e1baaa9bc0f71ed954d628b851909ee1582a99c5690e6554c6043922caa5f154427b8532aa5b1b5c3bb54d789ee535c29a552b8c124b52a94c50d0a0e14baa93c5010bed54968a882cb1e95548e41f8880955b036455685910a41548606b9368aa3f13dc37292b5a56a19222f1c5e30c251e2e3a584690f1542d606c90b48a3f1f8c928885910e2147aa8ec151099d546e29f8d08aa3316940b992b0aa2f13042d95515809613aa924c59d2491544e36d8b54aa23053c2b9440182ce0ff4200550f829a54360a78ccaaa17003400f8158aa130b24835550780561964115550580920582a81ced9297248243b8466f809619baa80c2e1210153fe38f887ca9fb19cc25a54fb81a21b5ca6e54f9809208caa7bc16b089a074aa7ac61b0b3a49eaa79cb4502a22dd2a78c049290953be072823aa9db2d74432ca01168d063e0c788650fa953ae021815aa063154481854e988ba326aa73c6c912ee0b3c16d9150a62b12e498a54e5843e43faa71c05700455386015822a9c4b389428945e18bc20712444c55d1111537e929810ca98353040e844b389661612a6ec4f70aa21452a6dc0c50389536603080e8a9af16842fb54d581a21462a69c5d70c3d534611d85f6887b10f42d94ac582a610cc79243eb87d60fdc2018ac4a6071d34981520fa41e0692a67c0dd268d53361a3810aa997168c3c252918b964a42156c4a1055953261fe83f11979531e3de810ca98b1ef408554c3829651aaa60d253021552fe3a58784a97b155c44454bb812a52e633086a8a96f11542268d04a96b1dd43b9872b240552ce04a84f0a963476c1d49108a027404c87f91b9072e4072a57c6890a6952b631886390d5152ae63386a8a9530a7411782a6a8a318e4250863f09465142a53c0ab2945523e14a948ea94b05d41ee54a380ae03a2a50ced92755527e0249486a93b02ac074549b84aa095c032882aa9334f849575497a3260e4c8c354958b3a167c1ed4bff854e0a7434192088d2b1a545ff549381ae0d2c08554918cda08e225fc59d0b3e0f62044c4bf011213ba8f1d1e32131523e33882f71c15478e7ec81871d21477e8cd91df0df6478aa46d3dd204a3faca45c38b203152262cc85f6a90f19b444d54858ce208e2a41c4650f1152062ce82b0a8ff035c19e810aa8fb03649a3547b897603829b7c62d26dd51e606b81d0a8ef001c00480e8a8eb214c087547386b20d4c4305471815e008a9e9d0ed24de4572588c4a10ace16ca34ccb110d324f4a0d1c59d034551be9c683130ce21dc2a2fc21b042e0f6a03fc17528be069a03ec07d000201fa92dc17524b551863a58745070d50fe2e985530c3d50162ab861f0b36167c29885f503c5477610b940491cf05a44734a138cc2284a2fcc5f923b938861d38e20a4df0af4937535382d64d4a43cc5c910f14cee2fd933aa32f182ca30466f8cde50fa407c67d101d0f4e03283d280b301648cb5397807e4e5a977c5c925dd51b62ea91368453083411447198e3218f431b86eb0f15519e0b89466a8d7172c2bf53ad8bae4eb2941c1f7250551a60fe8952a8cf07bc9525465836e18342fb536980de4da2a31c1ed02e2))))) (q (q (q (ReplayFast.packedGroup 6 0x167caf355eb8bfa053c0e04e1b8d4e386aaf4c6d7285d110e38e84432a59579e0fb92baabcb111ca96457d8bae15f430b5595a4a24d2aa69c1fb24793a360b881ed1d194a7e0fd94d2869b0d3494f558781ae5332a9cc4492a33111424b54e18bba518aa66c45d03a151e6212842903724f82a39c1f128794d96923925329994a0e36b93c6a4bb07eca1e525b8b6e22ba923c45128f1476e2ec8768a2fb05bc93c4eada4924b7a258c5f50ab612c406785129ccf13dc90b84bb0a2604442754e1b8bb213c266fc5270dd930e632895948b4f06dc238842889c3169c2cd85af0b42319c14d84e10d592fc68ba914906423eea5c1d17d09aa3ab2549c02d1ccd248604b922a866f0d1436f833691d32a4c57a892111d22e32490c92112a5248e28487789243111427e8b9108ee123c3b9872f0f1e2e3a474cbf11702053461c88e9171e11dc5c0818308c256345c1815d091e0f8c7e748e991d21e445c848e9924624844744c3999be30e45c74cdfa762563423b8b81029a060c307815d091e3f3c1f183f9170621841b388da98731e446318b90986f0e2c8e84c35843608642164c3385360682618ca670696328a0ead23103a930bea398185069e0d5450b4c2b99be1b7c6474c29816e03b25bfc8470f6e01da58cc60b26c92a9e16790cc945b1974a7049518b6648bca9c494f82de54623e6cc350f9a2a9c2eb8617250607f40c28b1903e22dfc0fd85d712a2253c29b8a2d0f3a1e5c61b8c390e7e44dc9f781930f0a1c9c37186a2945b06b46188a2d1d6230bc25c879d0f2e30dc61c873f268d1f3661a8b190f9a386c61b8a238baa25162ae86168f9b476c0c28e1b186e17545118c3302d230ac3a18fb30a6e496c617806f18520fd40a681890f9a48fc4a295a89867386c61b8fb31446386c61b91db24b630bc03785c70a6e06142ea854f1862491c6198851056e0ab41fa8c28986730cc25c84db094a4f6a923c4b90c02171c2b1814f0bfa4bac0c5871d0f8e1f34434923f0e6a491c3ea525b830a17543cb8c390e7e316c0c951db83064a0c23b848f24ea476c70d8c3703064a0c23b848f24ea14dc58c81f716fe06b40ff85d50a9e288c03785c702ce30c462592ad24621a4492e4e1b83064a0c92d8477091e49d470d91db8ab230ba70dd25b08ee386c61591db17de30e270dd28303fe288c58c81f716fe06b40b3929d0f8e49449a58e1b2b0d4a0e95e8aa70c3230bc2e392c72576187451185d50a6e153c0378c3718621a4c25c87d51092494440c932f16fe4a0c92dc79d03091fee2eb81fb24b51aae35686ab0e861fea937c129022a078a889d11324ee49bc8a95113a1ca444c16190d2ab3716f40b381ad02a6566c2c383a11199578e9a688a11035563e13d826f218952c68a38263221d21beac7886f2961577e1ca83a121e70eac87955d7872a47028dcd1b9071e0e9487a51b9a1fe0e648dc55a1852e08d2a91c4611d35509e0d08ed7034649e49f792df02de198c9f095a12025441e9f78663220d206e2fe881aa6db150c556505b83da416a814c1f129a529d62ee8c5a94e710cc2fd8e7294e30774a1344ab8052193c26a856f0956548c34d4a6385ea4e5a52bc1f726d929360b881f11d1928f63a183d89437575c5318a1b09fa29d250dca1b0f1e29ca517c4372b35286e46c8a712bae298c92b879514e9282e76b9307007a05824fcc2b90855278696c81b7088a22c421493e90ee9236e23084450406125a46cd5d714c6236c46c85d513f2293491e81fd13c205740a68445255e1dd43938a0b086e28bc36792030e821da4351869d1435282eaeb8a63088a27e4526923d03fa27840a6815d1416295c1f1901c9417575c531844513f2293491e81fd13c205340ae81f71416495c53a84612052117451e528589724a1273dc6ed205929ae0fb923c9437286c53580a107f239eaaecc1610349575eaeb95df08ee1e5c53a879d14e648f410095d91499577eaef879d14e557860bf8648abbf576c3cb8a74abbb019c12c55db88e249f2ae3c44b091639fcae355d9abb2280452b55d9a4ae298c1ef89f9086649f42248a3d0692122c4179251240a282c1a195d78f4229c2aeac6cd0ee94f1e22387748fbb0f7c3ee930ca38b16942cb81a4a22f1984019424fa7021d2c214824f0475305e287858494d7305c039806d14d543f633284b48953134c2544d419a821e743cd878f1a45027600880090139406e83d826120bd0eb61d691c5278e0eac1c8901a875b57541d69117073643d21d6c393075a43f2aeacfe31fce0e547f753c7a38a40541cc902ea38b0ebc1d4839723890266008800901314e9e9d393c705c60b3478c55d3824e00ec91b55d18e260dfaae7c65d075e00d411555cd8ca608aaae5c3bb2b6d5726131822a95630fa455855c781ba05ac0e94be58abe4c02156c5c717c9021e2ed82ad0046021c27555c580ae4dfaa62c1b303c512f606c8aad29890d6e25e84ee86b30d6c1ac8a3aaa93004c00c80ec9a8355243cb87a11a815526aa48d20ab872f743c78bdeab83085410b829ca7e71bac3c25087835a421c9f955bfab7a308c3ca8c26ab7b1e6c3c78c24a76b4ed408555bb854e0a7c02d825cab7311c40db927b0f1216c4a1781eaab6f094c39293ff0c4a0dfaadac65109aa01f49f2d3e5095156ce01f8667047156c611f8c02ab5f) (ReplayFast.packedGroup 6 0x1fc65f84d3216604b40698019105a058235bc1471d36056420892492949160e15d80450eb642ec84b806b094a3f5c0d08187074e15bcb0685828d53029c16786c905761aa4ad095868d530aec35b45798e02195405382cf05860aec2bc86a91d0e397448b8e8e8d530aeca108a6320fd15e60278e83009e1c0482982bb014e0b0c82382cf1e061aa4273803b024e12942bc46a985361aa2440c0d3003205840ac882d8ba24a2a3a8c1a327dd160e56785831595195632b80a705860b3402786c92c3641ec32a825f052a0a5c144908f1d12428482f802d09aa014c33b8c39107a117c423825311061edc9ff869b07e201ea107c4d5005a083a32ac6c9009e1954b0d44b3808a0aae15d8232814f41a441684b3009e411436482bb0556029c83b82330626012401f86671f923a149ba9071074e0a1c0c38a9e8cab0aec8fe960e8557013c82286c9014e1d4412f882d20da195c25984c9009e411436482bb0556029cad08a63051241dc8388e8520b21d5c2a6c6770a990aae02790450d920aecb0390652b0e19544104037806e0aaa416c04f208a1fce15d84ae8c9b0504ae544b3809e411415d84b3095e41b2259c6c9009e41143f984b3105a097c14b90710c9a0a2482c86771d0a135483480a720ee1d5c2a6c69b110220fc2a6482d8966013c82282bb105a5684838482d809e411415d94f90fe63a140279045057649a483684d5087241dc7e48e8520d206840c383a7159112ce02790450d920aecb039587008a08cc15d804f208a419425983810cab199c38290708a9b00b461c44b38576013c82286c92c0e561c02287f31d0a3f242a6906d096653f22a6c02904be0aec02790450d92581cac380450caa211c3db9069030e153426a90710d6f199c410465580520aec02790450d92581cac380450eb641dc32a82ab09aa1adc83847f3809e411415d942120e21fcc3829064901b00fc11947f3809e41143d8c2bb272d1c8e00880d28d53049c04ec03b013a034a2bcc0d309f61b24288404f85aa0b2483282e11e0e013c7428127007636bc3649399057602c4069404f85920b8478382d520ca1964364821d057601ac01585792c2e584c13d804f1f92010c391906f09a61aa406984fb0a211c8e021812d01a600640b081590ada174425681a72516117c0ba87f127c208ac1c590668e270eec203847706dd1bd614892b28d5303d408a812d1f1641bc02893e7095115e636482c90dea15e435487f3030e41a2354c6c905920b8478386f50af2011c015806b0cb20874406822b0fd21fbc42096130d521ec483b46a98e4a060c0ae81590ada04fc0a390670e261c8cae8457985920b847838047005601ac16a90650cb21b2415d804f1f921aa4406822b0fe21ed42bc8074901b1ec485e83a520d11ec6023857b0cde05840ae816f24551bd613d90688d5303d402393410a163e2c07f906e8af301447c5854781562032027c21d2c2609ec1d195070fe21ed422f814b00d606840c3803505920b8478386c90576013c85e87b1105a011c2a3854d80f601f402880f526823e2a2a3c2c905c23c1c36482d520ca00d41d1818704f6541c3f8845f217a1ec44168047153e1ed40a584c90a1641bc26b9071052243f482c929100a62b342a38074809f584c0c383a304f6052c03581a1153e541c3f887b508be00d416482e11e0e0b548328daf0cb20b7c3649399009e41c4331829120b2014c03d807509921534b0b84a920de12b428085f70dea06ac83a8a830cfa22ac354923d159915362648047096a142c2bc861f20de151c566404f829601ac0d0803505761a4402784d509ae20b4285906e809f01ac03d807d1592013c02880f51f164d049bf80470a9a13b2b0bc82d209d584e82582c920d1029e15d8439114619c43ad882104be0094026803f2c3a581cb0b95a1051258848398fd9215a584c85b91e320c60844053849d0cee014c03d87b304a61e8c9ff81410772192c8455621859e3f24836907120d2416426a9597030e014cb0fc8470f6e01eab0ec25f05763bacac38f151e1e3974ad082890cae3c4c7828f0b09aa014c0c393e500f5583eb078f0d1e0e0b3478a561ba08a4154166904ca17b41dc16490bca73336b41648dbc905b42b4164906c8fe74e647e447218cba135413f8a2d0fde1fcc420882d0e42189434d5509ac360b7ca84561ba0e60b1485156198c163502b0bce91059e3a129e5c03f27955856b0a904505ba41aab0ac2cb058e41329adc69b26b601eab09d0b709aa42b2b08d07105964282b07d60f20e60b2c851560f85c60b3c835560dac1a426c3ac90baac1b1d543a99096ac170b0483556099e1a0afc7835607ac0e0b6c1679064ac0f41cc1609080ab0f3c2478a82c31e0d42d6048921294ff03640d680c506a2042c2f0c7bd0f7e42d475085e091734a3c245459391721f7c22e8a7f2b0e1b742c985eb0f014c962ec932498b717643a18c5aac0b0184076538b809a4e2ab01c20b040e05c498956018e7e44dc99187270ed21dd435d86a283ab05ac39d845b03a957fe25c853d0a4138463cf8ce49bd3384c70883bb1bd157f621a833b091557ee0a783c4abf3159439793db09e61dc2afbc1ff258d57d60fa92c6abe71cbc2e79136abe31684a3255ef83fe48f2ab3d465088a118cab355ed8bfa54423c3c14d0f0e06fa952c1f7254a)) (q (ReplayFast.packedGroup 6 0x28d40538185032614dc9d78c751d6231b44b289670d221a7c28e87650ee21cf4903451d89721c743978c7b189217f42dc8153086615cc792885d10c6219c2f48819247e1f6c28e87d501ee06fa4afc0a30baa3ecc512855d12bd28969d780a292bf029c99186d90146175439f876903261a9c7d9853728da1cbc38e81851462257c51588d9144a12e42fe85b902a610cc2b98f2510ba17a49704a31830a31946378c410b72054c2198f252bb606b45c4495f8146029c2ea873f0ed2064c34f932324fa0614303860f2bb61f349c3836f0dd603bc06d83470c8213e46c39601082a17da2c9c6bb0dd50f3e90e9348878f0fa42c741ef835a229a053c0a308ee48f49d68077091d028e0f780a30f424abc0c240a3878e36ac0f780a70e3a1cbc0518593189228d463d81530a9617e2051c0a7079e028c2c98966879f029c2c98964814736ac397871d078e028c0f780a7079e3b4c3a093ef0d3a164c6248c7b26ee054c2fc43cf89f20f3a4aec1ad267622840e743cf8b260f3a40ec56b26ad164e3ca81ee879f029c0f783c70e3a31246d5872f18f60f3c0a98c51244e21cc43387db0b6e1c9c2c985f7078e36ac0f780a3014e20745c881b329c1207631a933b085e2dfa2c9c0a7189207bc1e385fb014636ac2ee85a50ad6518c5c8933b0c2610cc0c281f9254e4dda1e7c15318a2489c43985b70bf6182463a853f0c250f1e0f780a726b107be6d780a3014e31645938c3f18a631fc4af895d188a0f1c0f78b8d08b605ac222958d18ee4abc3ba871d0e4e481c46687410b724fbc34e8c68878f36bca9c8daf088a029c62c8daf187e028c24b83c71d0e068c93c92df0e4e0f3a1e3cdaf0936311405180a718b22c9c61f8c5318fe0f1c1f0886106ce1f3451894672b1a2e3463b81ad0b263a8440d8389073a4124aab81531f990f1e6d7849b103a311405180a718b231fc61f8c530e76509ca338b8d02d60f1c84783950722426c451904a903b36bc05180a7164e30fc6298c7f103a3afca33934d17193a1ea918c570e7a4b7a741d211085930fe05180a71b5e22c462181f918b20db43a18571052230fa6d7c0a700fe31fa62bc7171d3530fe0ba8ab588c20f72051c0a70146061497280a30f420612051c0a708ee028c247958d18b101de2b293db0e5e16040198845093e1994025950b0b521d0439e940500ee1922051c445187e029c6d58ab518ae1e5424b844918920f8cac6846318f62e440518b2a956b36ac24b8c3f188a2ad41f184492b1a118c63b8b8d0af22c9a65fc44508c6125a585d0831616423a4f0c46713c130fe61f8c5308ee32fc6d5c0a718b130fe61f8dab1b5d32feab98cbe9b5f029c62c95730f2a31ea6d5c4770ada32fe2478c4298af1e5455c4c43888a118424b4c3f814e1e5462b40a798721e840534c3b87e2163a1a0c5fb035a30f41a04c3989fa06125c0c53b25092dfe9038774814f13f40c280a70f3a31f2053cb27014e2ad45008c5309fa061439f92df2bb61cbc5c68c45237e31da053c4fd030a28043bd879d18fa49f43e68c53030a0fa40534b25802e00840c08b1091d301bc25c80db0a7a04348988520917305a41f488b9055922ae89f827922592206ac78e9e90db16343094853a25e3e9c19091528af306b42de9588827f15e409f8b1a908f170c473483d8e5e1dca40fc2571b121d243c247b78f1e31b23d4c78f18f51e8e9c684390ef115e60a685788e2711dc24786b783ee23a2354c0d9155a531a32ac1f724e5161e21c938b0465160e2fe95848af3053c62144ad835a161a108c5c5246104fe0a8814d1649029e05381850f4231fc0c28349027d0506419848a827f314c0b48185089204fc593925108661ea209fd5db171a4d2c59340a7830a112461d816900fe312405387a11889029e99186d9247a3ecc2ea80a7275e3102053c537014e28945f281f5187e2c6c5c081ad2509029e06d8559187e0ab4429936880ff1e5c0c24077894e1dc2027c4150811001602780a7059e01dc7818005209e142c383905080ef001405382cf058601dc3f9907d1e1e01fc8549093057601143ad90b1025a04fc7e983a7122e42ac3ab8a631d1606840c38033159d04fe022875b110101fe15d82c320fa0b3c78789170e0642aa03bc005014e0b3436482bb2c1e42743398820800b15e43808655014e0b3c161804f057601fc8238f032c26414c0028fc5030e01dc82182910ed63e2409f9051025a0db209fc051005a195c26984a901fe2dfa03bcfc5030e0b3c78182c3208e00b432b849d00a609bc03b905109a6587c25440779f8a36ac6d4812d00ee412428084190bed01de137818702820e3403b881f05761c4a03bc13f1f121dac821826f2b950016027807f014e0b3c78182c3208e15e415d80430a8e3e2402880051b5600b432b84ad030605842b685d10422211c3db81e701ea04b403b84d320a10846016886c827f084405480510f4500160168657093a084400c813f01a604540968f8920a202a40288005095112b6021802d093a08440ae81590ada006409f84ad01a6211c08a8f8901524d0a03fc579005a01ac38086550cae029c16782c305761aa483f8f13212e01143ad90bb0b060e0431787f504be0a2483086b721120e3c1dd807f02ba05642b6813f095a56dc41e407fa0c2425c84483bb21760e3c03584a526ea) (q (ReplayFast.packedGroup 6 0x57fc63fc559136d31ee4bc87b701b218fc31c943d13a61bc49714a4d803a005c63d89cd01da293263dc171036e007400b8c7b13a611c407681ea98f7519c3cc89ae8c8f18fc32186470c7218c430781da98f303647374c77a2e6456416890d698eb07b40b892a698e707d44444c6fa8d6228ca2c4c6d8f1e26ca635c8192bfd25c64b891cd071e0e647f24c539f5e3ed41dd8f9e987f4f6c0b04c3d80fe513c9d34c399872439c86a82c11e452c962d48764962347044e090f3237127068e083a1237126fe61e934a937b0e8c84149bb8e7e18fc31c93f2933f07d491e44db83da136a4c9c7971285260e24f93db1395255e24f800f00420564a354933835a4a1c76e49118e862c423dbc9110f6e267c31f86430c8e18e4318879d03b61e5c4df86071382175439f8a01263e2c92488c7b7133e24443cb89c0922330fc4de85d7122207c430d49118942159c61f89bd0bae2c644c989110f6e267c24f8933035a481422687df1d42204c62989bb28d651640a5871d130610cc1ef87dd037e0edc05e82d312ae1b5caa84c538f6e267c2508567187e26f42eb8b19132631ac4884c3f8f6e267c24f8911187e26fc62989930f3227048cb93db02e226ec635c983237e24ca629cc3f137e17743db899f0ace128458c942c987f1edc3cf899e91e717442bf47b78f6e26fc27e89c1187e314c4794c3f8f6e26fc27e89c1030630fc632c445093e003c32180210c621dcc0ac946b0e65314e9d68c3f8f2226f24b8d1cd28aa0e341cb91088f6f30fc4c987b702ea23cc634893317de27044c18da1137624442fe959b08ba25c23dbcc6918ca1edc61f89930e86260c6d089bb0c7e190c31c8631162226f4222846111620f74aaf8c5318d52c4630385d5162131ae30789110406054c6ce93d898a718e400b8c5298d3128c2b3946498cb30fc62189928f6f368400787b698b30a64ad94c3f98b226f461f93ad11e530fe6d089bb18b226f448885fd0baa0ee44c195e71266495c61f959a98b31e5492b89c098ab5424b0d4c5386ce0962628c1f3197d31263218c458c8e18c431f8c418c72076a61fc9c108b6264a61ccc3905a60b1c8aa4c399e9e0af479d4b918d7e1412198c33127e92e3678f8f3705923d8a5c4d3b50c252dfe00290989657346436f8ca496530bd421c4b1b88a24b645f0496582ce2592516c3a514592ae624a849b02322ade0ee94a2946b012411b497b92f61e544ba4a33ac223c4a4b3c54f0c3922767a58f1f057a3cda424c07702b920161f187cd829a3f3a3dbc02102c11ea604885fe8e8f3a6413590c48e334f748124713884e0ae431e83868d6f1c641c345ff853a17fc15344db82e242d21c2d22f17c507661319198832717d428840a78e8e0e141ec40a382a21c7c265407f8146029c03f81d91d621eda053c07f0e9e076440280a30326060c053807f03b2259c3c7854f18e90ab603785c502ce4ab43ac82ac814f12e403f85c5014e064c35b853d00de136c424925110324cbc0c1807f0e9e0764051889d0f9a1ea44a98a330e26028a44ec07f03b24d7a35bc07f03b2028c55b8a350f3a57dc0c2419380fe076444e8192814f028c25280a728d6052c93a853712a612e403f85c503b2227455b8ab90aba28d43ce806f030a4c6435b4ab78f1e01fa053c07f03b22274053935e913b028c03f874f03b222740fe8a32913b4af405140a780fe076405381938f1e2ae2053c07f03b21ea403f81d90146029c037889d091e064c2ae878f1469227603f874f03b22012053c53b014d064e30e80a2814f01fc0a785fd0b8a029c3ea87590ea606249309510814f212c4289227056e227203fc1d90146029c03f819303ee28ce40281848f9b17f42e3926d2bf5064e05380a30686029c03f81d9100a028c30787cd014e01fc55b80a303b232044b3861918d61574519806f0dba153c63986ed01b63a4cab18f9280ff064c03f8a6b0145029e58d80a703252c9e25c86db01b24d8c62547af80de036495692cb0d221da439a85e7a4621ebc2f38c4a96470fd40a88edc814f1e5c053818496372c6c5c74b1d8b8e4aaa58dc0a3163631e44a981d919021e5c0c28b2928d22adc623814d03fe28cc93a85370b963ac49d78c6b18e6171c7614b1b83b23204051856d0f2e06149d68ab7091e259c0b385bd0c3214dc635855d0a9e28cc639806f255a1b6c38686a8855b036429e84b902ce4bcc1564af58b3a1e12518c7591f2107660ec8c3894574e243ad4a258e3a232a4b3c0a324ea123c30e49658b8e01bc95641d98ef6064c0ec496183ea11c4a7a49038aba49d228ec5d7275d07663ce851d171e4c843ce80a30a3a2e3c1a18ab7080a31541f48b2908ee181c307861b03ea28cc1ae890318f215943e6836f089646540ee81d91f4a17dc06d84f718e5240e0518343156e101462a83e902d2258c4b086ef0e3a1dc49b9931e920315e424285828a3b1e746238b290146183c3e68433035a1e7422883490fba280462a41938146183c2ea80a7030a064c28e946d0e7e1da433193230e4e3b64481890116362c7c7698b230f9a1aec1a48775085e2804aed8b1d15ea257e1ef95c68a3b2cac0c9c0a7030a028c2ea860712be259c4b28eb118da064c01987690e3a1cbc39687270b461d0463d8c490c9216e40a9843309f24bec792419392be028c2ea86170aba) (ReplayFast.packedGroup 6 0x80410385d7275e29c228ec51d040126ae3a1873f08e9268e082807891ef0a3c47b499d86ba0d2451f489d913a267487182c121a1267616982c722a1266658f9322932f0754624854f0c3a0754624854f093e128c28984a1247218242b3801702264efc2fb48df86aa237a4c9c0ab022e149cb0249918bfa566a4c6c4712b4d260e01695b4845300e41144981804e503a3dbc5c70f6d195e2de95fa8953195c25449798732502a4b9c73f220d25ae13d8a2c92c701ac54949578222529a32dc5bd2bd900de32d8036929b51440ea491785ee245a4a1c303277902ee05d958a92830d1c19e818492631b8ca8f449d8b8e49920c7c5c7031d02fe24e80be925f1114061491f8c12535a489c463157924463a0868327dd243e2fd89be921b10d4a6d490582d6257247fc03b268123f6568814f168923ee3c7879d19a10c3e9d9830f00fd137e0c3807a8453197c26f822891ef016ca0048f1883248ba3a9d1030ea64422477c2d505b63c0a455d2bb0ac1076645581d92b3e09a413890ea915723bc455827504fa44ca477d0c321820a0c86341d984c2099c0ec417b8432002400e80b502f523ae77b8f01071e3bd2472c39713791e3695c85b10f19236604887b8919f058401181731165074606e845103a11ede29e8ec28c8f4a0c0c2463f9df23bcc1688eec8423187430b85d704010756467821103aa18fc31c88d90dce191c3db878f123d1ede0ea87b7257a1d3c007802112ae056c63289b311de268c36d814f1fb5238e1f892d291b3084431f86390c361bac57a48d7885e10d4311c7750a731b5c03f42118c8e238c46c853903aa1edc4d58c6d121a24140d5874f0c0228044c8873902d6084446b93e328ae255c477899d13464bbc25c8563252a188a108cc4b1d6208444ce48e38f36075246cc1d50f36236246fc0c50215236627e84450a7223644e893ad03fe247c3b9895711fa237c38e88cb139523663c781d4919f51040ea48c18b624c7a29ccc690a7122f6b0193788a7314e449786478f3a075229cc1d509fa1e3c4a141d583aa31a462485390c8e23fc92b89430f6e003c31f80210c72005c37386db1d6257bc9d6893101362324472895702b601bc49b814f1d01191e63481d5125e23ec4c941d58c8e075445e88fb136522f60ea8c490a72495c48f923d275a4abc4c181ff11fa1c7446588de83ab14e462485d50c2e157432381d5189214e42ea86170a6e22f44d1860718d21edc0078021003a005c07588d701b2241448d890d130205840d593d90bfa054c4c8845b1f0a4c4421084150fa64a0c7c08f8303820b2c03f48bd9b4214e20eac539189217543db95ef275a185c4ab853703aa244c46c88f7035a059c7588b271369075629c8c49275a57bc3db81d51182036446088e3002e31a400e80eb0ef631243db800f0c7e18e475886e7121e026c36d806f1ce907560078c490a724eb4010895702b6005c634801d2bde03ac3bd87b70c7e18e40ea88bd029e1b6c3738f8701ba233a0eac00f189214e49d6802112ae056c2ea86170a6e005c634801d2bde03ac3db80d9035a1dec62485390c7e18e475886e7128223c459385b903aa059448888ea928303640a786db1f0d191e29c8c490c0e191c9ec847718d23ecc2ae891b840248f2482c60724cd191e32388fb0f2e2662378c07f086a29fa323c5390c8e241424f93db12e646fc4b546478f6e037423b85390c7e18e448d8647002e18e400e8c6901e61edc31f86f108ea31ec48f491b8f6e03742268477002e18e400e8c6901e614e43db849f001e18fc01093db02c223ec378847518f63e144c18153131923ee4dd853891bb053c7754889812648b2438c0dd29991f5634b87d48d5f10dc45746478dd64c8a2a0c14f156114e625185670a7251944a0453992361abc29c88fb02ce150424f800f094600840d68647139a157495088890c3216d428989c702b626dc05e814f112e57ac7ea87d709a64d72357c53911f6072c2a087b7123621c435784fd04091abe0d6849f094615740ff8513135e02f40688963086a1abc3e9925111b91abe24f95eb0d5d21c64e9853911f6150424f84a3035a191c4e6855d03fe144c4d780bd01a211544b1884d086a1f7c2c18ea10d5f271ca6181be8a7315043db93e3243e27344db85bf0a721abc0fc89af123617ec309887124a225344dc46af8a824f8c4e687b7243e26dc29c85bf0d5e246c2fd861310e249444a684fd135d25369028a01132d1abe2a0921f136e18e43188a4d129a1abc4bc4a4d8a82487c04889d3136e1edc24f863f0c7252b437386db215e42e426a8e9292f3274c3db863f0c721b9c36d8697217123760b381ad039a03744bc454194ae1edc526854111ba23ec007801d002e18644db809b00de31a44a080eb18f1295e52b8a4d0946159c63fd4650401295e2a08017003a295c95280ea94af1edc46e85411902293447d891b14ae25040b381ad039a1f8c42c8c7f13a63ac4a4189b70db257fa63fc77b123606b452688fb02ce23742a087b70c7e18e437385430db62c9c63f8fc29903035406c894114af06dc52b45418a8231a44a04c7b8dc211647e0454191ba293447d89cd0f6e150406c8167123606b484a9224949b312446e8a4d12821edc06c8017003a03ac31f863912f231ec0fe89af123606b492387e310b21bac2a186df1f86)))) (q (q (ReplayFast.packedGroup 6 0x159c2b2856b0ede382416a83690076008c066813e86d31dbc184c30900fd09262b282931802053c5864035808e352c02a8d97006a000c0008de70ad2159403e8df504ea092414993d51c96300470183b90cbe15bc1158e0f0fde198c4118e3b0e65092602a807d1bea09d46cb80350006381cae687ef104637d470382478eb21224207407d808e352c00180011bce23dc1478e0d00fa381c13e82470ede1bcc70442479c0e168c2cb8e0f0ece1d5c602407d851e5042023c0551b2e000c0008de7042e15a42b385650b4a165c035827b030e069454f8acb048e383cae7856f0fe2380c3da82490d060a443328df5008e192403e8d6505a61b44554407d9bea087470482d506122aa2023c565008e43f428584c91c0a042403e42499c1e168c2cb8e070ece1d5c56742478006165c02a85a500d606946cb818704f62a7c01a80011bce08743b78e092a0e1fc422f87b5048e35941248d8500a201ec03a80ff01fa38146fa82910a16381c26a8e028493382403582170be2159c2b585a10b2e01840558023008e380c2548e0513261b1c124876b1c0e13bc26a8ac8849315a42b38565054e55744da4247800609ec3b78e092a0e1fc43da80551b2e061c0008de7043a02f4170898100fe3614184876b0e02381a02ac5650ad600940b0804b04261dbc02a8e0e842717c428b4055800615940ae81830ad6058401e8d4b04f6012c701865f004a3594018822b0fde208c4208755081625e41dc8dae80070e741d183a51bfa365c707802500063592012c0432b5d000e223876f00fe0b8470440018002000c1ce838b1bfa10446fc40038002098c2b280250fe21ed4001865f0cb219743298e031c12383c703850f27aa35946a5803100a6388403c80750992061c3378d968007000402a800303c326bc6d6400384c600943f887b506fa380c01c81e11aca000c1dd8df9043601546d58d4b00a60da400084111bfa08f410e8df5053a0b441bf88610a1a0c1a02ac1e11aca015410981251b59084e6d680250002000c1dd8df9082237f43f786b3042637d424182d10875084e012800100060eec6fc84111bfa1fbc359824880ab00941be8e030072361402a800100060eec6fc84111bfa07846b287f10f6a1fbc3598d4b0426091c07e8dad1bea0926248836f05761d8a123c26316221c0c03a421384c615942b580f5162201d46cb818329d5000e0f08d65004a0df470180390fe21ed43f4872504a60004131823d043a084c6fe837b0006352c02993ff048e19e470686251b0a0c646fa848d05f60dbc07a812d049118966a58e0306d218946fa848d05f60dba312c339053a0dfc4d192c086ff352c70185a10b2e381427584d3021228621b4c0f5022e092603c84d31c09000e1b48df5190209241238625000601541bf8d851bf2086c6d54c81863236144ab89a383ba36b21b4c48d05f6049c14d836886f7381c33b930f27fe000c02a8d4b1b0a36ac10d837b1bf1084e6d681e11aca00943f788230fd2094c0008263090a101c0c18c6d1b2e32040c38d4b024a36ac6c28055261e091c70383191bea124414d837083c3098c00080250fd21c944d1821305ba39bc6cb81bd090a0782737c03d2b5d084e6fe82131b5938ee3a7840a842736746cb84111bf20eec1094d9d8aca15ac01e8d9c934700941be8e0300721fc43da800104c615946a580531c422c4403a8d97030605721bec7f10f6a0df46b28e3b0aca268c7378d4b27aa381c28487011c1139be018800104c615942b580531c422c4403a8d970306056a710c0f71c4138ee00082630082012c6a58d9700a6061c58889811c43040c6c28dad135e37d24d1c37d1aca00c41318e05134601040258d4b1b2e014c0828b10934738146b287f10f6a268c3858e06934715949ea90fd1a96132402989a286fb1fc43da82630aca011c2858e0506fa381c9ea90fd1a961324015805300f6137c381c1830c4331b46cb437d8a1e1c0c7044025804a098c310400184c608f42d185a507ba388400087f70fd60df4310c65f0cb219747018e091c1e143c6b28e3b05ba1dbc6fe437d80021fdc3f585a30b4a08f41ee8e21004b5724012802b006a352c6cb8da11b5900062d185a5047a0f747108e01077a098c2b2837d0e4a1fa4000930f049a381c31095c9007200ac70193d51a95000613185650002014cae495cd1a96197c70393d51c0538861c58dafaa9e37e21becdaf0c4a38841be8df89c43168c2d2823d07ba553a6d7ce01077a168c2d2823d07ba098c2b4856b049a000c6d783871bf136be70083bd06f536ae01d85670ad602aca714da18aca15ac6cec19b02b532062d185a50436085ca2f8df91bce31ee1dd897c98f30b7c1628e0898db15942b594ea98cb367c0c38d50986f165ca444b1184ca00ac1d18187283e5722549c2bf1edd29c615d82c307023bc252bca5714e23ccc1668f4c94e30b8c167915294af3d548ae82cb235125dea738977058245aa526d4e7233528b651682d305b60b0486d4a2d93a63cac15e8f4293a70b0c16a8f18939b0e9461b49c78c5618b437449bf802e007407449bd90de10444b849bb8b5a1e0c29749b393561da2294c6090b4214a42fb486f90de26cc7108fe7074a40ba4dbc9b7237247024dcc211040d26deaeb8b10936b198c39949b390de38841ce83a11fdd26be0ee811f0922) (ReplayFast.packedGroup 6 0x4a22126c59f045e44a2124c5bf0a8a0d02123c73f0baa51b4117c6630ed103360669148844f0544546422597ca08020f0c3210652452a0ecc30524c601fa09fceb304e6469a066c27f2189031e2ee9288814b369472d856f1ca901d610c85690ace01d203ecdd304ea38da03dc2190ad2159c35f866d0c9101d635f907880ab0a7c0ec8860806f15a42b38c6080530a2ca0a40018002370c0148c590002370c2b485650b46165c01b8e0f0ce21da43994037806e380c0148dad1b3a365c2b7871d1c0e15942d185971bf61d9c1d3875719c900de0008dc300f619cc03e85650002370c44c802909c601ec2f88515060212ba014cdfb1a9601ec0008dc30b4a165c0168d97034a061c03a8e070052359402282ff006e04fc3ad8ac9074e383a014c0751c0e00046e1807b005237d405284af06020152052c0291bea352c08180751c0e00046e1802d1b2e061c14089831c0501d66a580011b8600b46cb80a51aca01d4146807b0002370c2f88235249e0c0428b40759bce014c01380291bea040c140807b030e01d43d980c71bf20e3432640c78ad215ac2d185a52aaa0e1a052c0011b86199c03d807d808a0bfc44d407b8002370c2b2856b2a0a37f42b585690be610ac1c3842908c201ec6b280291bea37ec2418d97073e06f459e407b805237d40008dc3176e382403d8c590e0a381a03dc0011b8601140148df51bf6120c2b2856b1a96011c0af8d97030e0e7c56340478aca15ac2d285972bb100de2d0859709de142c278402d8aca15aca824029806e352c0008dc3005a0a246f38053052e381c014825f05ee359401382f91c120bd42f985690aca15ac214842b1c420e1c1dc930f0fee1fe441f87b52b2e01e470184c9113100b60008dc300520be417a87771bf600dc6a580011b8600a417b8d6505ea37f42d2859729e2365c0d2839f037a061c54140298002370c0168439006e352c0008dc3005a228c6cb802904be0a2414b8de71bf6381c0298677008e380c26a84df0f66094c12683b90776192c6fc4047800212bc6e1402d806e00046e185a30b2e383c03e804704be0a2414b8de71bf6381c3b3864f0eae00b43398380805b381c33b8d4b00a616842cb8e0309de00b426a869b10fe220c12987b5049a01ec1f18cd6808f00046e180491c1e352c2d085a30b2e49a411b8e031bf6199c703876709de1d5c143804680fb37ec01b8d4b1b2e00a40008dc30aca16942cb8187034a01f412f8289052e379c70380530cee193c3ab84ab1c062264264935a80fb00dc6a581870002370c2b292691c0615bc552826f050e379c6f08e06806f00046e18295006e53e40008dc3052a00dca7882f521f500de0008dc3007e0a5401b82f505f252143bb40379b2e37ec0008dc3052a15942d1859727965084934862b0ce2381c7018e0f0ece15bc3ab8c1f04e250546f340358cfa0332018c597025a04a430f402b826a185a001c129041500066fd821d0002379c10b8003006a37f40158df509060b4413a80370d0600c43f787eb10462024052835f018e361418e8e0d00fa03362b485670cc23172063c6831bfa37d42418565045e1eac1dc8293080e352c0c181871b2e36b46368305091d02966fa80c71b0a01846fe84830149031e07a80f901fa04046b28d4b1c0a00ec02d829328350296341825904ba0a4c1dc8d4b080e040c0c181870c423592018c02b1bea09d401a8dfd05a2000c1128227006219647044037805637d401a8dfd05a2087401b807d860e01fa01bc031006e36b2018c0390062380c2878d64806f00046f380cd1a96016c0158df504ea000c01a8dfd05a2381c32982270fe21eec10b85670ad600dc020807d09c6143c0118e051aca029408380c6806f03346a5802b1bea00d46fe82d11c0e08747018037060a01fa01bc0011bce016c0158df504ea000c01a8dfd05a2194c11387ef104600ec0928da11b2e00dc264809b0306091a01bc02b1bea09d400180351bfa0b4432982270fe2117c0008de7042e15a42b386fb006e3834707868918c10336703802b1bea09d401a8dfd05a2087403582a710c2033418284d50a1e380a015c0030002379c10b85690ace0784706868911ee352c01586bb0c921984334866b1c0e383c70187570e4100ae01a80011bce078470688f71a9600ac13d82491bfa31e400182250fde1acc23b843a849300d46fe84850002379c0f08e0d11ee352c34482170ad2159c2d085a30b2e092435d86490cc219a43358e071c1e1d9c70184ef0eae13546874249806a1dd20f0c6d90002379c2f885a103c214d43b5824883c307841b486d90002379c2d185970f0a0deca0a86831c0e1da413e8759184d0dee36c85a30f0a352c13d8c1b0dbe2ff21b4c0011bce0a44124c6f91c0d07861248369006a37f40008de7090a07841bd8683052250546a5827b17ea1b84607437b8b46165c70387690eb2289c65141e18db217c42d081e10a690da63bf8e01092236b2124c77f1c0104fe26a84d71c06142c70240cd8056000c13a82250fe21ed40008de70df6033470693f11b09033602880fd00f101f60208565096a19ac02ac7051c11011e26a8c18806b000c0008de70aca168c2cb80551b2e011c6a5803500fa37d413a82491c0e033470787670eae33940a78b42819b01546cb803500fa37d410e80011bce011c6a5805b042e)) (q (ReplayFast.packedGroup 6 0x347c6738cb51bfa34d222fc60f040a28040ae8e0d1a3e117c6734e0d940228ba65fc847100a278465f4e07836e381696c8429088a307c9f48494997f1e54941807f088a2fbc307815d19ce381c0a68437040622c480e836707f23082423c84710092b269289246908f28043ca8aee87ff032c1ff4805900a211c564860f040a183494181b71c124c7c23895b9085a168c3a487890b4e23c4a9586ea9593211c3bd8a2f8f32560a423c805145e26540f98a1b0f2a38146808b750b8617ec2a5861319ce21d494d8846945f1e54702928309fa01fc6808b7517b6339c21b8ac9108e4a0499d4805945e32fc4028e0c9c27347c3cf8d3e9c1b2304704c7a11a3d339606281be900b32fc3cc8adf16ae33cc0ae8804997f32fc5174a738f363472517ce090f2a3394539927d089238347078a2f0f42191a707c7a1199528be3d08b57177e17ec5174e0d8f422b7a539cd0117b62dd46738d1f159229ca672c15d19ca1e7c56f8b5719e620164028cca99cb057467f8aed16e620146724e098f2a381e0ae928309fa111403f8b7519ce10dc5648fd09c0b13f45774e0385fa0db2700c0c5086e07126fec3490a7e053480448c191824ae2156c53d055937ee21987dc9bf3554c5054df58a92035ca908de7a4a625523eac5c700e61f52614c06f07ea2f9c087452980c616842fb8529185131ee1c58c7a9bc351ac28592749b9700fca484dc387ea404a180d50d158d09d61808275150d2a866e183f507be2a826e1cc0907c62a8a63bc4f701c92e365c6879f0f3232ea5c6ccb90f2632da312c62522d62e34163910498c70754304926698c331dc63182c518c1318e631910e939b36bc6d682d5139936be1c5838f273521fe776887f1fc136b678e90e105b643e2411c823272136ae0fc93348b7716ec9c74823833a0e344114da1913a18841c5838f144d3676a43875b0ef1365e092849a9b0b45e418e8fa29acb3bcc73181871e95352e11d842a996318e412e4c95a2b63d4c16591a69903468c7a882cb22ad31e616082d722e9318e63b82bf21d131868b982bd2349317662c8c5d058a0b448324c5da08e0afc8224c59a09a41ac15e907a8a5f1284251852f03a9309e03f8c23a226308c61382bf05b2436a613d0ed059a4332611d11324ee0b7c9e94a5794ae01fa557caaf046d307e222877498371cac3b94c1988ba2bc2549cc191526401260cd49715272a4c1cf838d23112a4e80383892005295e52b8c1918360b045494c1b983245dc16b8f4298330b6416d82c31e71208e3f78823143b28747f04a21863244aa3f8c3a720ad067651087f0832f0674ad78196981f004c003816098032c3405788ee8c9f00143278b0d1b7a02c45c247f18fe2438a5cec043008a25c24c0c5d1145521b6436898097334a643b24b0d800a2e645869080973300148394b0d857a4152477cb0d11de41541698f14962330dc95d4b0da08e54047844a2d99162cb40a78aba8ccb28b43324b0b807e50843ad8032945712bc5154af58582400c808838f20092b260a9814d15dd2aa616d914e954f2a9c7fb916d07364582553caa720020e348b34aa7874e0e3c7fa4a4d949a0b04167900c949b3bcc1618efe92ef25dc5264a2b94564a2a552c04526812a7e3a1912907b919d635d86748ccb199454f82e1154d2a7e78d82c91e6526064c090e6944351245104a279e5e0b0486f4a21a1a20b0c8824a1d8fde0b0c7f54719a9161c6250cc79b17c126d62ee871d2511268e4d189b5200a0e5c8c349b587460e2c80149a3a1c64f7c7f049938032002c0694981a35a0b248aa497980124e4a487c38f1b95222e0cd803d02b1220e16d8e1290470aa415e882290ff0b047ef4877875e401415e8ff690db21b488c82bd22f521b6161937090830a3411a483f8aca17da411c7f107463fcc404c2c920191fc6a239150899f0fe426747ef9ffa3fcc16a8fde8fd31cfc8ed47cd95ea4aea3ddcaf529351d8e0b385c3121d1d5e510879514390e560db842887270e4c1ca90850eae0e741d0904929e242321cac38b071e0e241c690a7209a53c47e84393a11e420c5858393072a3f3ca78909a8eaf420c842839f1f991c9631b888a87530ea4847904d07463f421d4c72520960ea47e74725873a0e7c7e243aba5461c941d583a120951c9684d839d20ad1c862fa81b90192145a381c70318461e546318c268e07318cade46d183f2022c0d046c782e654c2359c53f01ba147a042c08503411a6e0d281a102e2081a33bc7bd0f86494443b886d039919ce2ea93ae8ccb28b4876915d058e3d521e7c3cf07b512362468c628cbb0ae405d81bb0bed194e0d683d68c9f581cac3464d8b62167409a8133034d18965c682cf05c24342310c6210c4a46441c590f08c4b0e941c790e08c43467c8718399230d159e351803289c711c49bd44df89be114c22a8b9889bf329c2288bcc89570b1c1658dd289531c9c38d448f822a4dfa244cca1173a32346588c95237e2cd2207c40f19421e7465b4483800a3c5483982c720a9117e1fa87cc887716cc0d4c05f0351103e3cd87a11945102e2ec84ea880f460c7be82c722350dfe9a0800726fd0df63e9858d2b290dee003932c819b033474f436984fe41321afc25107b90c1626a8d0c8603054c0a68ade85ff002497f427582a22d5a129c3fd02a21c7c813422f845e) (q (ReplayFast.packedGroup 6 0x5ac9029251105e0f9c601876514ea1c9c3968cd513322e0466e41b1a0b6280423b856d09120d2493e844917522ed41ef8153127e24f449d89390bba17f401ccad72af606bc0d8882f10622fb440992270e7e1d943b4871d0e4e1cb476c83b7076215dc2b986490cbe00e41bc8f9b0d6a09124b2d5b11981050623b89650282576c48d41418282576c50087a113562a6256bc81b240255ea0a0ca012bb649f4224890102812596aed89648c7b18f43754ab181ce54ba54bc0e720611f5629d87d492cb288c5008a9712ca05063d0814f0b7a49f422484770ada2ed45d483e915621224219929b0692050254bc7a1135749f4224890115ae46fc56649658f422a62086c06f0a7a043247ac2351a35091612182450c51216647a843d12ca34744d5885928e62a5a4e2c0db2bfd21666598bd91a3a06b42eb86170a6e4f8c50d92470fc63ac49d788591a56117c69949ab887a25944d58d1c92cb1e7421e8965138928f60c280d511bd259647a843d12ca175ca1e81f103f62efc50d8c9f01ae0d2c30b8559275e342ca8180ef0d263ea44e5d28306dd22f623888bc938b1e3c68f4435886a01fa112c2250c3123d647a8aeb138a23d451e89cb0f2e2bb469f49cb947a2ba447a83e917b206b42ef844d24a220bc65983491396122c03f842f01852bb60db860708e249ec3c4859d0b461d249d787ac95d71e745764ae991ea28f467f8a01152f1e5c69f4a3d8f3a23d24e2c8f5087a26ae4d5879d1a7523d621e8d1d0f1e347c4b288f519e62b7c7588d0b250606144e28a1b253a01bc2a480c506aa51d24e2c43d15be0fc42e48961177e327c22b84ad04ea332a4e1c6d90f99259621e8d1d0f36346a47ac43d1a3a1e3c5008d1e896312c411d47c58b9201bc3e2440d8faa01cc20688508cef51fc06b867690af035c76f47af81ae379ca4945758bea109a21ec235087a4eb44e189c516e21ebc69d85dd088a307c9579283279e1b3403f8ce325323b4c21b93ef0d3e3074189821f21fe37546e983e1235e05d467e443d887a23d43038eb1258e48f495d861d1436165c2ce85370a9e15d451e806f12ca111460f92830a1a13fc03f80c51e1a397405084970936513414a93a88aeb2bb45738575132a215c54b496596e62d843c7869316ea26544b248f5887a08d45b88aeb088a4a0c03f815d19c605349b0443d887a2ba447a8673147923d611a89c511e92ba621e81d511ea3ac40ff81f716c22b9c6938a1b179203644aa87e30f8628f47d985371597237c539d28300fd28f67588d2b0f1e13f469648f5846a10f469487af1a7617644e18445183e4abc9e786cd0e4e076c94c9558887b10f447a8a3d03ee19cc69a4a3d91ea10f427b823517ae06dc23184451c0a559a47ac43d09ee23d40ff8673275e286c2cd859d2472495406a857502ce01bc9418c3700fe06ac0e687e30f861524abb48f5839610f427b823513862dc457582030aa21ebc69d8445183e4abc94193cf0d9a1c9c03f815d19c6076c0a68437098240ac298870f023e401a3d7c4fd0f1e34f221ec2351a6207fc0fb8a1b19523ecc29b843d147a29cc037928300fe37d45d3443d9a6232a47d985370baa495c0ff8a1b0c0e07542648445183e4a0c9e786cd0a1a01fc3d788f515162ba45778acb253206b406280d90db62c9c21b8ee71ae23dc40b2843c8f5f01bc3d78b6919b637d60628355029a10dc4ec4ca99a6207dc6548d3597b213f469a4ca9995213f42ba4ca99a6207fc50d816709fa32a45b98d331a7e14ec0d68b2699530ab46544d31846a2dc45758d3109fa11149418d3d00fe1b6c0ae8ce3029a10dc73d4c6b81aa31aa2bac57515d91ebe0b385c70c0a12e43d74d358f1e2f6a654c78f1a69215e42b82ad18c606b4545485796d2215c5744c6381b212e429e934690af37d465444dd8a9212e4aff885710b61f9435e84dd0e1a0432610c467092927660df89d9021d25965458b0316c225945b44a7395d607dc54b4a3d96e207dc5814a2f812651724e5c3e92bf908d611a89cb0f422d5a4e5cdfd0f362dca359c1ed24e5117e06e9314846b08d422f86b313571e8453946b38f422efcaed958288bf08d4359845e908f199c33887668d671acc4d589cb1402211a4e5c6b31a3a1e445008e1293571acc0d68a731c2210cc941879f00fe33fc659956b13951ace4d586b293930964a0a80072bb126ae50089b28d6726ac0d689c9136649f4224930d0f4249f420a8c6326461b6439f85dd1342327c3b2872d12621acc68949cb86761f724d5c1ad0bf6383c941807f139226cc93e844913564c3450d87df1d4238024d9ca2f1c1126ae0b584370eea1b3494185dd035a072c2fd844908ea26ac3059323261a25743ef8ea1038a02f44e58a7513663b6437584f70aa23894006800f2c01272e1b5946f24c6107432e8e2d072e374a4e4c7a119e5201629a81d4846b117c402823508c205d451e8383141607e40ba84610e860f742b8892f10be22c211ac235100b1e5427e879b1a7d08d692b87951a02495c4e489cb088a24bc9578c1f279e01fc67387270d9a481c21b929927de1a7c11a8c2107c2539222fc80508be38845ab87991c1938866fe8b730f2238365008b749bfb495c3ca8b74997f28046a048478f32384a22fccbf108e20143078a0108be49cc96c820b023e039c090815d145e) (ReplayFast.packedGroup 6 0x70c29b85d50bfa0b94063871d0a52054c2198347070602fc94185370bfa01fc2a087d70fb249ac3e1857311be16e406d8bcd0aa62f521c1c0c70e3a05d43a1856d0892114423f83d907ba0dd41c1891112b227242dc8a75179914a65d68a53079f06b449e936485cb0d24a6985fd12560f3c219928305c90f3e5d688c719890d1e219892b068e28420e1c5fd1742290c64881ad237e054c2198c990386031c3e9871d24a222bc2c685b91896329c2a98cae878f48f423b8a2304010896184803912020d243cb8343079e15b40ae899f1f6617543038477036e08941e38a5d2506181c03f836f018a3664a938ef2878f06dc3a1817d08da4b6429485b31b4611fc6cd4225879e112c1e384332af620c44198ea1253608944f292830a810f1e56883c714a524063cb83430ada05741e7899f14860d741a18ac30baa181c23b81b7078e32643a1817d25b214a42d989cb1b310f1e1e3890112531c74af2433781ce3a32184c03906120cdc49d87970f4233ac5ef892908660d1e22889b5017d06ce0b8860d0bba07b4a31834703662e1a19bc79712760c2401c87a102e217742b68ceb139e27440a983370e8611b496c86b307ba031c2b892e712220e0c76987ab0d9a0a4c35381a50cde317ca9a43379a0a112c21983492af620bc41888031d420cdc0df8a79127b0314539433789b63a3461280d501ce08fc19b8d36927700e449cc79712790c2601c8939127600e43cb87a119d60c245ef49398f2e24e249ec7a1197124ee01c879712720f3c2b6815d0f4233ac65c893b08660d242258225251e55ea49dc477197234141a492d924e6082c073811f0dda34dc36f900e92731e8457848c7918e29ca400c44f2af50b9603f83431f6617f449c88c7175a054c2a087d724d60b9438e85730b7215645e642e586863ecc29b87710d92143403f80c50baa15044ec87d900d6200449d82e4927314dc49c493b9ce62eb41ef876522523d940d2873d07323a6c7ac4939977229fc2a78cfa9203053c11292810a8111ee480847b035a17f40e187d7253616f4454847f1db924ae5298a5d237e2842494cceb17be46fc682490d82e602040d348d383160414af548c58a9e4c5a40dc5b3105657722efce390f8104365f3810c8a8310d4672807e879f054c47e434782e217743a18ed7141631d42b58147079d0cd62ae94d4861306b42de843306110aa60ba87431bf103c639d8603269a05ac07842258b7a150201cc5df08660d1c01c8a01044a06b48df83351035089601c8225055251cc1a38a0f08ee084429b85df0866054c2eb9283275e2e3c5e980c5118a06fa2efc225055251cc01c8bab035a0d1c52885fd1402330c2ef87df1d4224349418c46868f089492e82a8866b296c64b8ac90fa50aa63d0803919d20aa45ee91bf1402340a154c7a1080a24a421981530072340c1ef88d314ee11dc45e822901aa1b6465b83470896122c417883110063a8419a81bf055203142d3844718f924a601c89278f4233a2469d05b0449232675893af14da196453748c7835a4814450890c918b1f643e188df01b62e7a461d05f064241aa35ac34906ba290232cc0dd097214ec9a3430996464a0440d4225940200e41128acf06122b648df8aed1535089601c959d0ada057423b814f1b360c2430585fd0cb22aac97486ef0f921c7475087730ee2089421795030386408c0d585f709fe1c2c810465995da0c2222fc53b08bd12062a792fc861328042b6815d007256741848acf15b2054c8df8a9b1582112c238901e861311dc01c959d0ada05740a78fcf040a0c2401c856d02ba56740a7900508ee15b40ae959d1f9e081423884808c9f1e845ee4577a41a0e1a240c481203d0df63d08d02861323041058307823e073a123cfd1213a15bc85342458f0a1b3c5f142419f4e4a4c8a9422988e21e22106d34517c5073e98f84710b624c4a0d8c471036e10b20d7c307184d050633283088073050401c81b0817f06b41be40398bba00e405f8fb30a6e06b4500873f0f0a1b6493e84490bfa51b43b4871d0d2206bc9239205039e320c2c68ac4835f0d743ef87e31d422254486871100fe1b249e340bf80720d0c2ee82470e7e11dc3c280f51f664b0429b835d14021b6493e84490c1651b43b4871d0e4e1a4476c86b5017e24a449582450c921aec360864e817f10cc0a9835d0bfa2b5cabd83df035e20bc418883517da3a844099227112a06fc1db85730aee1c44062820d0cb216e47cd80bf048208a235ac0f50e7e1e1493e860b124a249c5c989990c922e9435d86c101b6193e9e3877506de10546c385f6807300e44b994d328da3ecc29b81ad140249f4224873f0f0a1c74393864f148a10cc1bec81b06fa22ba327c1ad0db205ac8df88d1146e234c58f8a4b250a3ac4524463d8b2a1cb43b840398686280493e84490bba17f4a6988c9140a230c46288c71406281c0a9843307be0d2401c43e78c6e18f20d8c7a1036109164958929172a2c7c06d8bb0836306c450095db048a49f423b899d0c16272c23b820707ce235c83d43e79b62111c209807f018a193c0278f08848b283452791bf14b106c63d081b10281078e2f981e28363235c82d8a0108ee15b4244927d0892177439f81b1035a09140a9881b0fa649440e7858d24763c92122c1ad26461b6493e84490bba1cfc4c389851982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3efa52bd4a11a8100be7328107005d03f607e8e6501f239c2185c30b14ad03f607e81031dcd1a3e76992990ed2166c3474285850a09ac8a4405f80be03aa134c2691d810a06140913895df042484f420983ba0822575ce531c8e15bc6cf428385063b3414091d485070a141418ec0862f361418b83151f7d2ba65748e99050a4442574c27904ee3b323a3c74704ee098474f4ad983ba536218ec31b063a3e7256bc78515931a2c12e4ac5821203f47dc4ac38d760bac32e46c38d860ba2560c7a50d060a4410b86610d7e4774a128ab99da64172174c2e916412aae50086e8954719b417c93ca95372eeca748d1094ff16f45914a59a96e348c22d8cf4948b544c5ae4a1d85760dca505c9c90db61b7459849ab94161b744d54a0b9a6e1b7c65c4a0593ba2b6c0388aa293a7274c6a780d701ba29824e9ca09177a036c5cb49d181ae036459849cf960e1a4c57f49c996721b7c5b7480993e603645aa47ef943a1fbc15e8808938b00147ec49b59ec243fc16391688613428c184904c93571b6c655480d901a08cc02481a09037352440d499d8aa213dca77952a930f1c740638a5492e7051c62f48b3a22a3dc4163917882e7032c459816f02e60ffa4a7cd5712a924fe1be81a680e756b4786406d80da285c0398a5e80db01bc0368c0c927b1b7436d8c9c927707cc9394937868a56921afc74d06bd24d6852832320d524ae13c904c924f154497e953d262d240675980f71f4d23fe9dc8f6c91af1dbc3124243801223220b6c24302d90c1e18388c082db05b41e5464fa44e129432748c989f6389217dc2fb00fd231e19d95c68d6b1ad461846f185b6274a117c743045d12a639e84a88caf044447f424d8b620932327c5fd0cad186e21e8b56849f11bc127448bab825572219c0b515710df62d5894e83771554733418d837613ec95a40bf895e31ba01cc79d031a00e405f885883871e5c579418d86fa49d429b89530b96070c0c6843303e202fc463837d017e4ebc94186f10c3510ce1be86070aca063407a847712a608040db85f7086602fc8ff92750b964a0c27d84f909fe140403f8a2b057218920c6c1c306fa49d405f848b06fa4f8c2198477017e47fc1be95f50abe193c46392050fc24a6c3cb818c918f1e5c5f0464f8f2e341a0e1c8d706fa11dc32781c328e603d41be80bf08ee1ad407a85cb0c0e4ebc94180ef00fe079c1b780c51dca32b45cf80db17a5070e2e581c28c9f0df44a98433017e231c0fd947314b61ad432748c786fa172c23b81c395da070a41ac06f0a7a043a0c6caf319da34bc0b3814d0b8e063230dc7971a71122e3cb8a7a886702fc01c8859106a0df42e584330915070e0e1861a89170df44a2837d08ee080495d44338f2e20d41be80bf080a2bcc65d843318e629ec35a8ced017e0df42e583f5029a231c2458b1b1d624ebc06a8d2f1a72171c03786df09b9231e419929b031201bc7588d2e906b20d41be85cb017e1e5c9f188c714f6283c520874b035a2322463c797106a0df42e580bf1d624ebc5008cbb017e2f846978d39035a491c994845e886702fc2198a0119d920d61a1837c8dc31b844e247dd8c121d34a8b464f817e283c3278a51035a1f72418c33b2af52016223807e8c9f296c2268a0e8c7b0d8c03f437d817e11dc1be8d408aa71284251880486fb02fc23b85530c9e32fc1be840f089a06b405f87a1069237ec67445538c1600e405f88590aa617442b28471036e30d4624931f045244ec1c2455388ee154c10280bf0c9e32fc207837d23fe55ac9029251105e57f403f8447211e10cc4934553817e11dc6a084770aa6162e10588c08aa702fc23b8d41007202fc42c860d0aca06dc23881cf0f1249ec073922f0e921baa2a0d1d922d20ca47d843b18e3a0ec2244c44d0fb90f3e1008952846b1cbc06340bf846a02fc2be8540844b07eca5e40bf846a02fc01c85530baa48f411284891402534c50d8fb30a6e1e5c1e78cb4891328042444553846a02fc01c85410c7a534c50d858b106210cc2a94831aad20d740d687971a021f74673458ba9a6286c2c58fb30a6e235c1ae81ad079e324c3ee8c8a8c7b1224a698a1b06ba24d449b8bb31f6614dc2ea873f24fa4c8c31e8449174e2e6c219957b28da20d439387c3163e2f3c06d88df25062e2a2a0c235247a175405f822489131e5c5ed423580721224ab982350f2e280469e4489807202fc24487a12be620c4af981ad0e5e1dcc217844700fe52dc3cb835319d61f74682448988ee12244d98540891308d493e844908ee338c5eb8cfd086606b43ee8349091120c63cb8bde8a831e5c69e43d9884a4ccc21440bf80720f6405f8541068601da2a9c79719cd15067d983432bb61e5c9418a1b00fe03141a8853715de339c0a68c290ab234b2294d549241902fe3cb8039017d0f663cb83d888f755f49ec88b2886b14c40ea43d98072267c05fd5db017e0d1e30681b72bf102fe11a8d3c80731e5c1ec8477086a00e405f834727c6084429b8be114f60f3c65d43478f2e10d405f803917c20d1c579443587b200e405f834308f61ad47589283086a01fc3cb8af314f634bc0a780c500de15244ec447babea0f6605f8039078f11dc6a043838826105c1ec4347829e11ea184c2e11e190b9616381be844b11dc0e1c945040102fe1848039044a1e5c1e38fb329a6) (ReplayFast.packedGroup 6 0x8261048aef20f52e866818d00833325ec0cc406380c607643ba8b9f8dae143403f8c6112f71bf438791aa83334694054c6ff23e5018e03180a906ce336a054c06319b60d840cc80a900fe1e244bac491128d06663ba82fd06de02a4286878909222e82054c0630eea336c1b080a903320acc5cf86b997fa265c49a86cd12f60c9e2b386a30d1d06660f08d8300fe22cc0318775126a1b3461e81e11b06154c4bd86a28153018c3ba80a905660664286877519b60acc34f83610a5e24d419342b3973e360a054c7750a1a018c12f80a903c2360c3ba89350d9a32ec0f08d830aa61a8c51f854b12e902a60f0914722e647cc7dc86b927f602a41594cbb8e161bf48fa44ab800212ac6b84ba1a14a1bf484f49358e4e1dca193d3d7240d066615184b72a525712031c19917420764031893517f5018e5d081d9033233ec3ba8bfb04da0c9c5c38bfb197611aca4e80ef00c654a265dc34b0ead31be6e98e17057a00025fec669222d2e860cc8ba117f72fe43cd879517f64c8c5fe4c3d8df22f6e8888f6d058e45d2273d10b22de0b1c7b341998332330c37f82608333139c0cc4947ac2a3c32273c88109c304bc61e41998332099a123c15d048d06664408775187a341466181990dfa2f6a0ccc66109c231bc273941d1976251c33f81989a0b37bc6e982631c6d340e3ca879b14f534069aa8a7699ff049480d904c99f733ec5879323162933ee66d81d919fa1d1c0888cfb0ee933f61368c3099f7098436b8c2e84c30984897493584da044c49a4b87a25e454c19191aa84f309e489793c1234d1d1e5c38747225d336e66d8ce7973e30c2122c6d50489338e769877299b70784618c40f264624e649c8c3098df19842708c6e9987452c88a826323b131be27384ff18dd32ee27392f895d3044c5744cb98d56509218bc317018608da65bcd9704fd01ce039907a862f001c01f94090505090618b824095d301840ee949c85070a0c8d39193050e3aca13fcae921ca3acc13f91a680fb206c03e8e1696c34a649f74ac5958a2d84759425b8cce0a3411b8007009249c412d4c7d940207225e4cc7d1d1126be4d78bc8996b303c99c46ab8d06502403386aa99671a0c9d54cafa7da1da2014d3cb0c5600a2656c74b103d0da61b48e88920315c4488825c86d30da48504723800e1c8a07ec0fd12012ade0558ab699570aec58542ef815e0bbc5c2420d841a1e125b0cb61234932a63dc85b127dd329e0048d9c9933326418f8f39020a45ca64cd1e7020a3d9a64bc3211e710ace3fb925f0565324e195832f23d63944a264c8381860dba51fca3f0f2a290a4f6ca3b007227b263ecf0d01ee3e3a4d7c9af1ed603dc7dc49af820a03fc773432d865a26bc74448539f720c848b9431185760dba136c31110a509ae70c8e1718f9098613090e4827f04fc136826b1d990a0689782811d3d31f60cc907a84d331f4135826898fb3acc137919284c3098c1309192970f1d1c5c390e4804f014c0134c75a8724f2a639d3cb284219c40194247848e10f2637c5350ac131967448f0d020a427a624c30d188f02ec28a4c3da09a417c131908e986b173c2ec8898986332943ca8ca083d705c40f54c299e623a7c0829146984f00fca424c25a5060db2608cbfd0f2a2fe258acb15007230443cd8c12961f2c3c01c8c110f2a305260ecca100722cd2355c0650d55303648887690bb202825f3cea91d9e0b3c7324bdf98ca38da3ddc78b0f752f765f78d8897b752c48e94bd9a2d2475c16490fe97af29043cd8a3e97ab4fbc99882a291032f54440913897ab2f54132958f21fd2f5674c82631d812f4e0948c54979f13dc9f54bcd896e386a196cea9063e3b1a133c32d04ce4754131911097933b2c73280fb1ce1123e030848e97672f248f784d71d910c961928bb2979313442698ecc9187230c7c74325864a3e7418f8fa2864b0cac192912a97732ed487a838d1fcd2ed61c583a320292ece7db9145064245ba133c26706592ec65d891111d320a1c87f4bb1976209ec13e8ecc9763475413f8ec084e347d48ba83291f75099e138826721fd2e365c68f309757095c12a862b000e08da5d3cf711e620c8c79c4ba183c22e7e19389af126909ce76695371f75033613980cc97373ef477382e11f2d2e5e1708f66971f095412b8011286109ce5c7826704e63a625cacea91da20ca47384b8fa2223b341329148926b24d482f4327971e0c9c8a5831f22f12e3e8b791eb06464512196d149218a09f489c4327865a0c9c8954b8d9ee20cbc773430d861a30f20f0c1e1229644ac1948f9c83c32e340f083231f7d2e368bc832f1f452e2e102907a970f0994759490192023d325b0c0ff1f4d2c3ea018b0e833f2a440378b668333067c0cc85b28f3350645b0879f0f322dea5b0cb770f262de25abc79516b92c5658a8b0f0f3e2c4a04fc0110012027a394c729108900be593802e956f0a9424a8ab7093509e613c826104da444213cd0c504f24522598cb8d1b1d288633e86850ed1136626c81ea8f4f05447e8431594021e9a188c3151f460c447ce4315862a2882593c10902063daa577caef1d112b165628ecb020239c258dc29f0d1256ea0bcc17907b52316462859b275d2bce022804d0a2d0ad6075805f05692b6605a8ad8804f009c03c4af1816a536218ec15108790c6618e914b0632)) (q (ReplayFast.packedGroup 6 0x325a00ec775174e007434780270eea19d414295e903b10bce08b8098850b1dd407dc50d0131027e8f88ecb09aa47b200ec775174e027c5878267003a1a3c07d8285013103ee04f8b0f01f6099c00e868f0eea009c35d82f303b204e49fe86ed0dd2149434284950ed2165ca2642f384ce0074347809902564284386907a81330264387870b234d08e641d80a9a7a21c2c630409f84ce1a3c0548774813b1c6c9014099a34a1c348f8401d8d1e1dd400e894301321d5c6e580fc81331dd400e866d04ce1a3c11c401d84ce1a3c07d8775004e09e43ab87f9003a1b5c35d850d03b208644e38098803b03ec34782670eae1fe40138775013e0074179826d1821007635d809d142600723fcc7750fdb03f43a2c50d15891a3e3ba82670d1e4fa4612811b023e04543a28b9f06ca1f464a3807e8e8b2c3c1b582f901991b2e3ba86b98dae0db2347c775004e1aec61286ed0dd2130481846439d520b1c74c44e1864a28fa133c7750cea009a07dc775004e203cadf80fb015309e433680a9007e1b5c11b40fbab7e350440786bb01f60d9437686e90982154427b85312786046c9469269019903eeadf880f06da0be413340a189360464152409f813e028407d423984f202a401f8238803b00ec9eb801d01a5128e1608f6a894300e44d3443582ee5312080c4a1094610d204fc1011dcd009e04f8775004e1afc10c84e1016a0f243c287450e92139636a81da89c3027c3ba80270aa608643fc40fb9f4e03ec8d24327a7d2154c18cc6bf043249fa07cc6bf0cb9027e04f80f9050104067a681011ed503e619380270eea4fa42a9809f0d7e086418c8367110a03e413395be864f009c3ba93e90aa6027c35f821901f21dd401382eb079202e405d86bf05d201fc9f48ba11b062e34062891f064e452c7278c931f7d0c9e36e89c88633009c3ba93e90aa6027c35f82191a8203e65fe80f883c355bc532879714f104fe178866d027d065e00887d081330ae400ec01d16c2026207cc68f0065027e3ba80270d7e0864330809f05e2065c15c801d01f224d419340f9804e1dd404f80f90d7e0bc415c80b51b060c6470c8e170cb9065e178813f8d7e2aba07cc0270eea027c17886610d7e0a5c557409f8eea1b5c3ba8027013e03e441d86bf00fe508c19784950d960ae207cc09f027e1dd4013829b05d6574c07c813301764abc28993d509ca1cbc35840f9804e04fc3ba82eb2865028608380f91f71027e3ba86d71a8204fc3ba8661004e086403f81e10c721a7c34e87410d022c3c2708d4d014233fc197809f0bba319c0cb816f09fe1fb492140a1985e09ac05044e19a821dd4013866103c21a7c587813f09c20dca0cbc5dd01161a043a0869d0c72065c633858102de2324921409f813e0f2209fc7750dae009c09f87751076066403f942309fe0cbc35f87ed05710cbe6e98e1705a635c2159c64303b5078635f8219126a076a09fc13f0eea198401386bf04324fa42a989350c921a8c34e868103c20acc27f85350ac204d4440849717f61ae4a268def1b160cbc72746b997ee3942159c775004e1afc17582e901760f24ac68513001212d20f0c02704321dd435f813f05d624d49f485530d460daa09fc13f0e8e0a74adf413f9a821dd433080270d7e086417593e90aa6078415984ff027e0d9c6c183c90172247c2b086a1256a37c4728832f1b190ace4d78ba106ce04fa0f0c7751076009a09fc8812b7d018e031813f234a2c9c765413f820a041c75940639e9a2c9c732402780c61dd4013803f0dae521a013c027264604fc013877500c619b410a8b8703c200cc15294450e4e003c366832683c31dd436b8b87004e1a7c03182970eea01fc49a81e105661ae25d3c6d727192e1e3ba86d70eea4e3403149bb85f25682134c03f195d04fe013877500c619b410a8269027e00fc01987270eb61b3c620868e827f009c134932319b602a41528b0e815304fc054912e84d31dd436b80270eea018ca10893504d21a7c3368215137509a666d8027264609a4587497b80721e5c3d08b788ff34dcc3c24027804e018c10a87750f0a1d143a4831b932e481a0f0c2150a1a2e9a013c02703c2350462c8dc1063511ae36b8d9c804f07840138281850211aa3dac2a5128511ae8d586f9234d0a0637f870d23e902a609f8280804f0784031877519f602a401394a10f6a11ac03f8ed9248a08541228ce70aaa07523dacc4f00c511ae37f917905823dc2013c0a919f603d40f08775225e46ac5c38eb308d63d34a50825f27f21fe43da8027099252e433f878488d733ec0f0897b234a045c095849b19f902a667d81e11a823164235849b024202a267dc31b00c61dd433682150f0a3b643a289ba99cf1e143a28215174f14bc90349bb8d9a076a18dc1e100c61dd462c831b0dae01fc1598d8288d707845c38d8286371dd4022830326810a16098849a85030a1474f426984d20a02017c02f1d663d3408291a485672e1c5d382c1063507863ba80630cda0be467d81e10246339c1b38237000e0024159878908d603cc27b89ba99cf339c0f04cfb80c633ec0f09483056526ee4dd878483c3018c3ba866d042a154c0f08d830f0a1b345f14cfb8eea330e17c836e973f0be49c640d181a20762054c97b015103460688b9e98b309b46c1431ba2560c6c8bc4b9f98b201fa577cb9f03b1) (q (ReplayFast.packedGroup 6 0x295c58a8279019a0bf40938372803b1dd401b81df00c60cb407d82f30eea0074031803703be0cb493e873f1286009c35d867d24b217643758261015606a497a80351a0a0822130c83b12860cac136835904c10bce3ba8063006e077c1968943063e09e4179832b907609b45fc87a117e90c7e3ba8063006e077c19680270a1a0c7c088850f06550cb617e836a863f009c3ba80370cfa19840ef894300c61aec2868101126a192410c820904d61d1a0efc1df006e018c3ba86d706d50a862508914841325243d0894a83bf00dc00e80270eea182c35d86d70f4611aa01bc0630eea00dc0ef82fd041204541b742098eea018c01b81df05fa0824093836e84131dd4031803703be0bf41b78775004e00dc0ef86c30252143c104801d006e077c3ba85070da604a401380630542040414b867d0b26485c9e194b90b5e16b449a899928be086c82f904d211e31ec84242a185fa083e096836e83bf00dc031877504ce00dc1078123023e077c14fd09f0e164282107c03700c61dd41338037003a182c3ba802706c601fc1078aa3025e0a844a3420f853e040401b836303be00743058775004e1aec107821926ce02ec00480b9107e1b4c0c68e25186e1a1c278420f80c6083c207829f03be0c7a107c29f006e0d8c0ef801d0c16009c3ba87730e5e083c56193670176165c2d0800909e23892107c775053e1dcc397871d0da624d400e873f0202077c031921b179a4fbc4cc820f063f2fc4385832c841f083c2708ca1193e3214a8d9564853f00740138775006e04d4305829f054336dc561429f83be00dc09981350eea1424104420f89c22af2104cf8f214241ac82f8e89213a0c8410741df8eea00dc0318267006e1dd40ef93e9052e0d8c08f87d083bf00dc3ba80270cfa164c03182670cfa1aec27b92170aa21dcca5c81010e5e338c0068e24818726b43cd89a6806f009c061852b0186026401b801d0c161dd436b807f004e1aec0318bb7107631bc05884090186318437587730a0e0a7c29682a1087652e420783d9128244bc8a9831f23421e0c0d481df25ea528c2ed82088877182c39f927d0ebe10ea150c11301a10a7e3ba80270d761bac0318101242e09b429894b90b5e16b43878ce32326517c4b7896d07be25a2135c12501a1075601c879d0f422dda061c03700f714343ba4037806e1dd401386bb003a182c2354037806e1dd401386bb0d1e1dd401b86d709ee09aa01bc01d0c161dd401386bb08d601ec00e80630c161dd401386bb042a19b406184ff006e0754375856117c619f493d849f0fd2103c1ec826d128203bc70b81df0bed00de00e80270eea1dcc031860b0d761b9429380370cba09b42078997126a266203dc02700f61dd4150829e80f71a143ba80270d7601ec347c6eb0a5719f404c407b8eea1a1403182a1081e007401386e500f6023629586d704d501ee10a8101027209b4046807b13391a1600e860b0eea009c35d846b004e1dd435d85510dd619f403182a1081e127c136811d0549127e35d82f1194e0ae2150c01d0c161dd401386bb054211ae0ec86d700fe0cbc32e42a18542007493e8775004e1aec24f86eb0cfa11ac36b8d9d270a0774a1a446b8eea04e4046846a893f1dd410a801d004e1aec372928d093e338a150c01d24fa182c3ba82a103b21b5c27f944d065e01fa150c775004e1aec2a881d50dd618dc36b82a089c300e43d08b3487b30f643cd957087b329943ce8a76867b348401c8b76865b214c8a3432b8d7619f492c86eb0a5a102a14fc29f053a19f4a5d42a1842a2c2caa6406389fa0072020c60b289900763ba80270cea010400e8063054a0a7c36b8b0a850b192494c872725be080a050ced317310106031801d0eea009c35d80a10cea1bb437486850082046c08a928d0ed230d41514041804e1dd435d80a10dd21a1431d86390dda14ac66f87250cea018c00e8c8306c2159c8e1872f050a144c1358e2500820a8a142cbb7054600ec5ea42678dae0dba050c063003a1dd401386bb27fa19d437686e90d0e1a14050836106ce4fbc3b485970b3e13dca95865d0a6214341338aa3050a46dc5e44285804e4ff403187750d761ba43428675003a02843b4859706c219741b384e1003a02841b380630eea009c35d83610dd21a1433a876927fa165c32e8491118628fa133c6bb0dd20d84376868709ee14c4286807f0e4a25d41af83d88143009c3ba86bb0dd21a1c37686d720620dba031c01d0eea009c6a0828504ce19d4050806284d712bc28940638eea00746a0828504ce009c33a86ed0a5a1aec37486850542337c6c18ba100c6125424d81dd0dae350424d8ba100fe0cf4135820285432adc08887b50541099e14287750656099c01f8d832b2609b2133c267050a0a7c00e432b850a00740138775054a1aec33e88070dcd0a166a0801d0eea009c35d836106ce01fc33a86ed0dd2360c5d08687050a4fa466f832b15462a946148c65065a124464c432b804e00746a0877506c201fc33a86ed1b060d9c5d086bb0dd21a1c1428cdf27d213dc9fe832b00ae195c28984ab128e4efc279432b804e00743ba867505450a1627b93fd242e14c4286828515462f242488325158637bc6c5832b1c890a169fe8285018a0d9c1b082a30d1e2b0c9b38d8b1c92065ca3380d7139d1a3e4ba8324850b3cc46b88ee71586) (ReplayFast.packedGroup 6 0x18e00e801700b6018ca0a94090d120a02031c063003a085c3ba80670aa601f46a082450f0a52fc345826a80fb019c00b801d05160a4c03e87850f161a2cadd407d802e0074033828b00c61dd46c182410d7e20ec1044067802e007414582930eea1aec3448aab1635018e00e801700b600a43ba8063282a2094a0486390199018e00e801705261dd4014800f8502016c149890100660a2c10b86bb0d122c6c7698c5b001e026a00bc017005200743ba806300ce01f470187750052005c031801d1966019c03e80fb013a3624adf8bef162901f661280fc80cf0f645d08bef103d018e00b8029003a085c3ba806300fa0a4403385530a1a04043c2868b0985040641d832b1b05019e17e806706dd01f63ba8063002e00a407d807d0e8a0f6207dc7751076005c01482410e8a2f5a03ec77500c60074033c6bb0d121bac3748bef25b614345e7406380521dd40318267003a018c14482910052085c3ba836100fe019c2a9807d135e2f24139849109fe142407d83c9255e02e448f8c37084e158438b835b240d03ee37c88b280fb005c014802680cf00743ba86bb0d1213f43744063802e00a407e83d9004f13f45d04017805200743ba802700c60dc400b894d127207840d480fd1076090200bc21724fa0c5c40f86bb0d121bac1e6825917fa12a400b899880c7009c014877500c6019c17e836e80cf01f4013806300ce026203ec07b00c5019e00e82170eea1a0c03e850d0d7610ea031c02700521dd413380270052007410b877501fa078499186bb0d121b5c49a831503b219b40ed402780521dd401380631c061dd400e802700c6098407d4063804e00a400e877517fa018c019872704da04040338cbb064e47c2033c2170d761a242c98b1f0dd1018e3ba8bfd0052007410b86830522125424d850d0202118c03386bb0509009e3ba806300520074130827f01320db436a821702021b3c94c82f9135e1da40138bb10b2e166434487bb0ead09fe3ba801d0052018c13682618cc2502400b86cd050d018e014801d0eea09fc0318361051201fc136810104c20c7c5ed426d84da1424992426d896e085c2b086cd09fe14d434486e9004e49f4234826c80c71dd400e802904fe026415384b7042e1b3436b84ff0a12521c992800f0ac252bc031427f842e1a0c148828d0d4e076435f807504fe0404031427f8ac21b5c30480f8819b085c5fe80272532303204ec0fd128609fa03ec01d05260a443ba802926461fb40f040678aa600743ba86610d0600a410b86cd050901965d895be80531dd400e80cd00ca00a417e836b09c204b40938067025220ec4a1836906562fea033c6830cc2502435687a500ce143c2054065819a007403283170eea03340148943003a1aec34486eb282a096400b807d04fe027458a83730e05027635d8689042e009a03ec6bb013901960148775107603344a1801d129a06a41208c3117f6360c65b86830cc25024a1286ad00ca1d0c2ec807c827f24ac850409d8d12085c407849f24b100a604e80cd003a0c5c09f809d0aa6033400e8775005235045878bfd06d630c417582f90d9e1504143827104fa0ca61949114850f085c34186ad0bb20282014c13f013a033400e877506ca01fc23587a52b7e360c0148885171e2ec40978c42805309c42a0828704fa2e5401488b306533e5c19490d288d704fc1b2809d0aa600743ba846b04c3085c35f8ac1079202ec05c826088d70074066813f06ca1e8c04e877517fa01fc23584ab116613943558c3c89cb3754a1b8dfe88d704fc1b2807f013a033400e942517560d6209fc09d019a007409f8317995a1e1209fc317019a2c3c3ba809d1862090409f86bf1bda11aa18bc495013a033400e87750dae0c5c2308b8e862f00743ba824103b22fec336831689430a0cadf409d803a1dd406684a109c21dd400e836b05f21a2412c80170d761ba46c4874b27fa23dc10b86d5240649ec2b486270d5602745d88b1489c31a2435d8bdd0dd1128600e80cd0eea1aec34486eb282a550a24fc5550877040467143738d1235546c4432b84e20c9e65d86f923e503360668327003a0a44094812d053d0c9e066836300fe0d9c00e82910512085c3ba832b0aa60d6435f82b9017602e41308d410da60c9a130cbfd253209821accc3d11650cb67d182c71f2d0cae066836300fe007414882890eea1aec34486eb0dd20c545ed8551063f1c2c9e442f38c863992178ce991cfa0e5c75e4279a41a0812135c40f04ba090400883c8819b1dd400e80cd04d61e1434582170aa6130a136c01725b509ae3ba86bb003a1a2406686eb0c16085c136826b10760c5436a84e517c615a493d944d0a4a280409c805b25b509b631882b284d709b43ba86bb003a1a24375827903b2485c3b9826b17fd09e61458bb72a8509b63ba86bb003a1a24375826d0aa20402136c7750d760074344821719c503363ba801d129a06a4066883b048230c424d812b0331098661b8768819b1dd400e894d035203346c182410d7e082412086bf05e20ae40efc0092b2503363ba801d129a06a40ef86350199077e3ba801d03be082636b807f284611aa04ed2991da602720efc94d03520a3414041a9842e1aec34489c70e4a1922066c2170aa624d49034063926a3b4c2b340378b3616b42ca40279da600ca00ec03700c61dd40ef8943003a)))) (q (q (ReplayFast.packedGroup 6 0x14dc10492d918d61ef2046c03903b9019609f85d52576080430b8537275e3ac40328039011a03445308a69148e171c25c86db032229543a184b9068e4b6450d80d50a422154913923b0cb5023609f85d525760804032842f1d620434046806f031d06463008260831f00e42ea86170a6e4a0c1a3807f06aa0314a8789d8811b00e46778cc707c60d1c0468d0a821b04fc2ea92bb0402019421780390baa185c29b9283068e082403f87bf018a3a84a8781be80cb04fc03289f31d622d4c03785c70baa4ebc5aa8a4509ba036c5974065827e175495d82010c2e14dc9d78eb1085e0434941834700ca1e5c5b78b4516ce27fc0cf8b5116ea53cc30084b907ea171c0e4819102d2158c13387c70f92063c434889310261be439a83c307622a72086c13f0baa4aec086820084cf1f9494d849d29e60622086c5d5275e3ac4941834725b2019406a879716de2d145b389ff033e53cc1fa810c84c305a439d88e70f8e20642f2886883bb1e5c54841db8f2e27fa0e4c79716ce22e45a841998eaa026209fc4450c0e04fc2a784f7275e18744dc85970b3648e40eb85f6827f3ac409f803903ba08441008537257616740cc89dd15c62b6c56e8a9504ce12e40d6947c833304fc01c81dd0402254c0178eb1029e066409f803903ba08044a9802f257616d4758842f039253d43e684490db2160c5048bbd177601bc4e984dc839307240ed826083bb04fc01c81dd15c62bb4133c0390f1e2b920eec13f007207745338aed04c300e43c78a6883bb04fc01c81dd1a2e099c20291ff04c1099e01c82419d62343c03785c71a4a1b6c120426180723ac4687806f085e333c3c38245818a191a120c4dd01b6328a0eecaed03b902360b480390b1e023438e80c52bca06120eec13f00723ac40e481dd0a9201bc01c87c50f1e214415b824107fa3342120c03903120534668420980724a0c51e92d883b700e40ed81dd8f1e34620edc54900721f143c7884b244e48a466841c98072492a09fceb103922d545a98a8713e62d6c09f853d0f8a01bc3c7885116ba0adc2028879168d07260ed81dd1d620724108853704021e745b28b6d160e01bc1ae87970d52270c5bd41dd8f3a2bb40d441db8f3a2a3a0e4c79d13f906a63cb8b7a8333299c6878d170f6e2f0a09fcb53150e27cc5ad8b55055a2bf208ed2bf25ad017602e92388233150c76a4111977e00e45814101941200e44f340fb977600e457f40d194be00e44fa40cda99247fa05bcbc307fa2e8a04fc93d16550276a1793788133059c0d685fd029e4a1c974408d829e4e7c974407d8e724bda039c03908aa113c57d406580720d4c1ae89ea80b71524037836f1d7100be42c861a80530014748401d826a158200bc6610cfa1ffc2c9400f803a005c007802902360a3c3654029801e00bc01480170eea4fa436b807f06de045408f8946805f00a400b800f003a1dac01793f1062e019400e800f002e00bc3d5868b0d1a4fc46f587750ed601843b492410d72048c49d931701e500be01480170eea003c9f4801d0ed601841b3836100fe00bc5f7805b06b2123ca4e86092a52119c2d08497277e4b52017c00f06c201fc00e8029002e1dd49f4876b00c2072412e868d06b254a42474029803a003c3ba8289173d003e00e800f002e4fc418b8775005200bc03987ab0c72209403094091bd63504587857100fa0464066407da4e604fc5c540738f561a2c030940927e209a418b8d40805f372c03e4029803a003c00b93f1062e0184a048029001e0a0c58740298052007400b800f27e201843d58deb28120c5c34584a118421da492080e88053007400b800f27e2126c0908198801f007400b8775001e00bc145807d00c23504014807303b202744ab407381322bc2014c217005204745c88c7d0a5e0912017c00f003a005c030808d005e52740398d41013b10140e48ad6805f005c04681130eea20ec01780d0813331f4114408d802e1dd401781d9003a2e4400780610daa01cc6a08cbf18fa32c418c4073802e00740178061116217fa017c02f0eea005c0558303003a0a345c28017022e044c14f402f811a003c00e801700c21dd40398d4107b200bc9dd809c80e71dd400e8017051a12540398280811b003c00e801700c202646a0808d013b1e14a5f8ac8811b00743ba80170d761a249dd808d0dd502663ba801d002e018424d812103e6026436b84ae81334a3428980b701e501ce35d86890dd211a40e440639766027a007c01d00c601cc149800f0ee901f624a843309362ba40ec4073803a018c1498017023a0262031c01700e652a400e8251054e1dd45fe821700c649f403e4063802e01cca548063003a1dd41e6809d264611cc35d84a9137e122a04ec01700e652a400e8251054e1dd45fe821700fb19d403e8aee80e7007400b8061051a24043ba8063013a2edc1058017003a1dd403981e126464eec04c409d80c2125424d8ad915d207740ec828d1202080a031c01700c652a4500801700c652a400e8251054e1dd45fe82170cea01f40ec8117033101f635f81db05662ae2031c01d051a018c39f8769186a00743ba8bb726461aec3448067a51a1baa031c01d051a1dd4140805b8d761ff2014c1110516076200bc01d002e018c14788f7062e154c02d9409104a1dd4551802906da0bac06695bf1b060ca4138827d0a81) (ReplayFast.packedGroup 6 0x2b8c3c88ae4865700e4140409d8f1a02742d3429f85b60a7a085c039021501f61f8807c86530faca6440cdab3a033212dd42104b50c9e1ce8bb4863f31dc3914111887a044218cc73d0e510c5e0328772862b233c0ac418d8036063217ec5c708190bae19c89cc856705d423d41b3aafa06ca156c3a510ed0a7e53886f085271d048d7428fa3f6289a145c5fb018a152c5c442878f2e2de20e4c54303910a160ba945e85071e545e242818f2a2b9213fc79b135909b62a2853f04da344213eccf500722d32139cb0900722f12138cbc100722c12136d2b71a3109ae444820684d305bc6334267843608640d84261819a1892122d59d0c49082631588a483bb099c9a941db835a253a0e1c8a1269906fe96c85768217042c54183df150906660a5858104e9042e1f483f5167503c60e18ae2814717240a683fd0959019607880a30072066403285d7275e0d0c9d693e31d62042c068810114c2299c0d6873f04d1042e07880a30072066403285d7275e185c29b8343275a4f8c0858d17177a49f40d689d3193a11241a582452981042e03293ad0bae028c01c86170a6e10bc10480f102164c8c36c806506864f8c0518039275a175c9d789d31d62185c29b80fb2bfe216c0c7c6bd11be191a085c065275a0d0c2eb8199014600e430b8537085e08245e140f1814600e40cc80650bae4ebc9d693e31d6210bc08581ad031e03445308a6914ce12e42be8a471436158c2dc942901e2261a0c7c0a3021606b401c819900ca175c30b8537275e4eb4758842f031e346468b8d09250615f40c28cc91a2603141aa856302a616e4a1489d9112e1c7426680c701e233c20c7c0a3021600e403285d70c2e14dc9d6842f0411042e0518039033201942eb86170a6e4ebc1a193ad27c63ac4217810101f62f0c5de8bc50db64a0c2be81851746044406283550bfa054c2dc89d9037e1f5c3ec926b112a15cc1e2871d09aa213c3b840a3833201942eb93af0c2e14dc9d693e31d6207740ed80a316b627cc5a98b5510121cfc500826b168d028e0ed81dd033201942eb86170a6e4ebc9d693e31d62280405189f513ee27f44f8873f02d627b432c80dd04c1028e0ed8a0103ba01942eb93af085e028c5a4835d02d611344e881d324a220bcabd8b3e8147076c50081dd033201942eb86170a6e4ebc1a193ad27c6181c21780d901460d7441787bd02164a0c03f818f24fa03bc1b78413082a3e846c382cf227a3eaa0c7cb4f031e2d0a135c16b18c609862f4932a83b7077403285d70c2e14dc9d793ad27c63ac40ed8b5316aa20245ae8a450972148442d87e70a46117459741db83ba01942eb93af06864eb49f1928300fe076c1a882610f2e2dba130c0d90f2e0982133ce7f2af5098607789c90dda0dbc7d641dd833201942eb93af0c2e14dc1a193ad27c63ac42178101160e2bf458081dd0e7e03ec25c8afd06ba49f4500878515ee112457d86d901b6148442d88392af62be20eec7971611066603285d7275e0d0c9d693e31d621d3c0cc803903ba540c13080d10d264a0c0c289ed01de0dbc4e9833f1f5109860ee819904ce01942eb86170a6e4ebc9d693e31d62181c2178039035a1d3ca819283030a03141aa81c9199234241eb869304c22162134c65913d9099e0ee819900721d3c03285d706864eb49f18eb10c0e10bc07d86932a062e8c01c8a09250606141aa80c52b562efc130c1e706de3d4a0eec199007201942eb86170a6e4ebc1a193ad27c610bc0ee878f14d23464104c647039303640d680c50bc2237a0ccc0650bae185c29b93af06864eb49f18eb10f3a27cc57e8b5316aa20243c78b5d10ca12e42e2860502d61ce42f392ca81474c449c1936c80cb0194963894503fe17540518199151e00e45714199814601944a285d5258e07d40ff855d24ea10bc0cc803910b22a543298ac68333028c03292c703fe2a1c54183f70f262a4403289450b3a49ec96381ff01462a1c0fa8a7d0b2e10bc9418a01082a01fc5428a812a560cecae38a88814701944a285d50b6a4b1c0fa81ff0aba49d421780a30392066401c85fd029e2f0c49988a923fe11249678d2508ba328a0ccc9450baa16d496381f503fe2d0c5ad8b0716464a6c941883300fe1e5c5bd8a01169e2cdcab58830814701944a285d5258e07d40ff855d24ea10bc051885904124b1c0fa81ff085e28040cc42098bfa00e4a64809917462ebc38f8169264d06660cc81dd80721e3c5e240a380ca157493a89450baa16742cb92c703ea07fc758928300fe028c0178b3d15fa2d4c0a8871f07fa18140b384cb0e6e1ce4a7640a3885e100c0ee8a0124f6112420a952b01460824a7f8b4b1666231c5b4420996762cb44638b3e81474b4407d8af902222bec0518b0083bb0774104879316e908263c98b4529fe114459c41dd8f262c220ccc19903dd072642c8b72833f34443c78d0e831f1134abd40a38e7218040514065888a019209fcaad0efe4c42086c1ad01b2312c92988de80cb04fc2ea92bb0402576c032408d86961b7c4744065827e175495d82010c2e14dc9d78eb1085e01940468a8713ba2b6c56e8ae5158e180425c86db021a2b4c39d9283036e0d1c03f8adf04ea03142b185b9037e1f4c40c88690dc214840b289132551043609f85d5275e01940468add15ca1b6c7588adb13ba2a1c95d82010c2e)) (q (ReplayFast.packedGroup 6 0x57dc069439588c60e52234d28300fe1de48fc8c2286df121c007436d8a1a185a130c16926a10916122826084d705d41358ed6850b1d2c142436392fe00e44834055a5060dbc1b1836d00a90dbe02a874d0c6e05d4128835f07b60dbc248952325990dbe941836306de01521b1c05508d20d8c1b3825101221fec4c082a30d3e32fa234c17500aa17442b287dd0e9a18dc23484ab095e4a0c5f793ad03f20d6c99f92cd0236049c25b83db2a460f7225bc6ed105612dc4d58d7e896f21846388d44895f17442b2823527c635043a68b190d0e1e12255c44502ea12bc34484aa895f1d343c28235095b01946a0405580aa1d340ba85d10aca12b441582510d0611a46ed84af0ece182c03295be895f182c032872f2b7d12b602a817509571d341f7c3dd08220f6a02ac74d07de05d42e885652506260425583dd07b612b463385b300aa131420e863b0c7217442b292631846143c2bf8155256112b63a681750aca174425583db07ba01fc20e8e4c89571d3441582511036388c43043ef82ea0fba1ebcd7d1c7d0d6e222835b02ea2fbc30783d7004e0a043a18935018e311455a82171222575476943d797de4a0c307957307ae063c14044a189423b841718f9889430b7c16e8ee8893f127c16f82dd1e29127e78182e320a906160c28fce878741a47e481871d090d6e22284611c0e127c222846117de183c2509573188622c421e820306ce0f0c1c2840d06ca05441ad871d099d128624f860f17de0a0224fc44517de4a0c3078027031e55cc1eb449d893a0b4416f9080893b411c16c9054892b09b46dd4259981e09621f7c5d107dd123e05d85f68917159406794d088f758549d4894687df055c907417982f22cec1fd8b4e82f30f841f78b428043002c010814702f111ce4c5879513090c9e8098327073e0e247f14385870a2d12206c40d161111ae8c98759234d10ee75886b0878700cc54f9289189a0f0a145c28b087511a62e8924f2712521441642579222095a233c9ff004e29e222ad4df2a81113e34f9560888715d41338424877f2cec22d8af885170efc5018459051510ee52e8a1108ae290a206c7951609102e3a085d92ab10f36032849a877f116c145423f847e570a1ded2dd151d0e163ca8b4086cb2a343ca8a9086c314c429984c110510d7660c8a9886b72c5c3ca8b1286971b7459a434597c649ea19bd34f16850ace3178386851728e422e8a0685030a045bd879516ed0a063cd878f16f109b634a8c050d2e335a133c5111076144a117d049071a412a013c4fd004e039c117823f0c1e360c06b843d07ae054c013843d0b6e152c1a5828b0bf2110c03f423f8f2a28620c7c18f001d08be136823f04ce13f401380f5087a16dc117840b0a961e541a08c90845f1184458874302ea15c4117885f07b908fe30780e7004e03d41018c4304ce13f421e840b0f2a2b446488457047d099e27e8266847f06b42db8167109a08fc3b1426781ce099a11fc14f0fbe1f84750929b11a5009e307823f004e08fc3078445001e0a04159422f8bba11843a188b102ea15c4117836107ba1a0ca0486ad181e1b1a159d257079908fe136823e850310dc311423f887a039c159823f035a13f4222840b02d60cdc0fc849706ba112498681630fc62fa43ca86fd0a7e3244603893719c203541404337856613f420583d701ce08fc21e879515a232442db834108ae14fc2a2941719c233641df8c06847f099c3ca9257047d0ace21e85b701ce183c5008445188622c400781f906ca0d9c9e28135023e05743d18267035a1e5447e82b30a7e0a0467042b3911a0b747f442818a8a0d6a133c795175908fe3cd84fd17c1063e21b807e830b0e947e240e781ce18340f18267036e11c40c285650ba21e2498f913b18d20e120c2c18510b216dc11f828103c6183c073905b117a035401c85fb0a96184c0c7887a847f078c07382810c1e416c0c283d883c70614140860f1a8106161a395db03c61e5414085fb0072347c2db854b0c2621cc7508cd102a60cdc2fc89290309078e07385dd0f2a05c414080392bb629a41598e8d03da1acc26d8d1903c633e46528c15047e14fc65286ed013e0d148a6812322690dce750833782a60ec2159c33714d106ce0b881ed17d6183415993d90365004e00380130629078e3068deb03c6526a140d46701cf0a0430780e706e6162a140c3bd0502053430780e706e6078420683b114e50a0601c837305010ef630780e706e6082c46083bc886757cc66543bd8072552c1b9c99504da1114307800f13c20dcc07383cd07ae102cac6843d02ba053c9418463036e1114214842700fe24d406283870016264c9068d9d1df6202c776863f1dde0b7c9f483bd204910362fd8ea110e6152c985440b8f2a3312201c07f07d710dc222800e84db183c13643e9873a003a1ebc60f15650f363ca8a528787176437a43b1886e33921cec43714e50dce4ca87950c1e2b44136c445001e10dc497807e845314a435b40e784da073c073847124f61d242d182290c1a48d437585a711e206c21b8c79b199d0cae21b800e84db314401c860f1a820cac2e1879519a20534136922510ea4a6c1a3837102ba4b64939812101ce1bb404f903684db1e541364371807233444738cf886d32a5c2d0952a86573144195435d86ce510a1add21719b10d66389842886a3) (q (ReplayFast.packedGroup 6 0x22c093928300fe389460d800d02ca481c10f8055001e063c1368179220509a612b8aa303f21114093928300fe02ec23d41a3932e095c2228093011604cc2948bfd0bba049c0d18a2f0c7620f471282430be217b413492428347095c222813303f2049c94180330ae217743b481a318ae14bc2fa80bb085514be01980930bba1da40d1866f0a2514a69418c730266049c6244447932e049c067893e84db097c136843704be1a6434b8b6487a74a0c59043bf877e2d1202cc5290b62167c3b280651a820f4c93d8785088e4c7c4de84110826105402c89970b621c6c03f85ab0b4a003490384090cfa007c151836a8a5321bc4db8e9b183614a21fdc3e107f633da294c52902b914b616f82e31e3d14ae55083e107e60fe45694529832a0eaa293d51b1a1a14ec68a4525a41a4b649f04523945e06940b7817527c106160c2852307461fc2291d09b075e412a117c52311ca08ba291cfcd1f9e0e2c7e24185830a3f72290d53b2b222992272c82d2516173c06644e189be373c72083991c51137e26f890f1bc5137e1c583a51c65132e2658d6281472a9c05184c4899f133c7b283991eb1133e1c583a51ebd133670e8e271b31132e1608dc881470e9c1cd80a2898b2bd447544c3908a4b7c0ae44b78b322c9224fc49f22da0e2c8b3449f874a0e648b0448789be2a6a1e0c2f70512382a169cd671b8a0b4c6fb42ad8cca22743b7801b055a0e9c43f43ada1ba0b747a24309893e0c221c8c39b21350a7e1c883ad071a0a7c7f943ad95523cd21c8ca4d05860b3c1c68f4886c725dc1c8838d06c50bc617883ad237a0e6c8f243ad85e20e9c1c691d0872346347ae82c122c90d8e5268ffc85e3410480c838f20490a3e70a8d6e850b0a4465c4217842e3f7a13fc1ff21bd085e7f582cf1dd907fe89382cf1e5d07ee6e28ddd058637220f8c1f1072e0e8c9ee82c922c107c638c82c91fee0e2c7fa41c39bae37642fb40e9a1ee447c1c7910081474e8c8c3403d909225c200fcda10b75006e1478f5721e1005601e9514801b03a400d81ff131e07ec4d6897f002a085410d890b01ce24b40b5800d134216dc0a9801f136249f4224895d2bbe233200fc90b02a6039c496816b08b60e744ae400d801a006c074890b002a039c49681ff131e07ec4d6897f042a086c39795f303e2070c4d8400d803603a4485801501ce24b40ff898f03f626b44bf860f003e003410b821b02b2066410280a31f9a0f047e341ff803603a40fd89ad12fe00543078215003e003410d957d11da170c48581590332039c2fd892d040a457c7e68fc5085e0e2c49941fb8e9e006c074827f002907c65be814b267610bc4db40e98f42005600d82a1001a007c074815900ca085410d801b06c6005401c8dc311c103a600a803900ca07fc1428909002a006c1b183df0072085400f800d04361e7448c883d02c2404a00ac1ff0036269c07488d51216005449682110a6e06b40328a012702263c224930d12de1f8c06b87c311be188a074c01b134e07c400d89a700ca25fc10c821b01d2121c05140e983f603a2051c01b11da25fc48584c5014626b20ffc01b075a07fc25b81f1925a005600d897f003e003407481f102b2242c0328215001a086c00a81f503e22354476814d1d62266c04d806f05e239dc1c88e78896f0eb400d84c3096e1e3c4d644b780360eb44bf81ff00ca085410d89b700360eb425b84c52afe05ac485897f03fe1c7439789a1119a16e4758899a898b006c485897f003e00340ac88ed132216044d043ad8f2e130a074c95300ca085400f800d0436058407483ac8987006c4d88039123912de10c821b03fe0194243c449084911ce1938bb883ff006c15040e98c8a18cc91e8732803711149c080e9042a086c00d8491136e11cc94181fe88e71914319923d12a61cca00dd28300fe086410a9263003607fe0c7891508ca1e5448e401ba506003400d848681d34e040748465131503a6074877b08e61e3c0ff923d131103a64b480e908c64e02074c8d10036005449280e901ae4e0432082170c76086c27e846113161ba44be86dd18a512be4cb9578892b2cb401c8c8482cb07e42228165093508ce9c68233008a0c2a0b2d28300fe1114070816506ce13f40fc860f101a02042578473092912be093847a892b265c27e835b088a183c0d08385004e306c0ab8e9b1a95020600a8081002206820b2c0e106b607e410c8165095e024c040808b132e4a0c05d82190c1e13f411d8385004e563441f86b1092912be22281f90eea4a0c05d83c9017206844bc85d128a620fa12bc1f9288505960fc928306ce36ac0488011095e17fc12e862b070103869f184c3096e17742629283088a126c0708367188632344b282570f46300c0b281a7249213f40b793ef19d6563462f86dd099619d451088290619132e752914304f6432a0b2d3e3098612dc2ee84c5088a126c0708497126a548c486808b024e04cc4cb9283088a2614ac68979047610ac1e48c4681c3265c9f184c5098612dc222849b191a125c22483670bba24344c28edb24f2068436881a3175205942d7816f049a024c099802327de227c66a80e126462d0466e89ab035a2e02262d3e30981130e0fc84c1999a00e45a044b7a7c633a43ce8ccd09fa1102009c2dd21b100464cb8011002512be152955b053912ae1038482890f) (ReplayFast.packedGroup 6 0x10ce30685e08807165c3b78760872f00e447a433b8676447c87b839b1fd10cee19d91c7072e40e219dc399075e405a19ac52700720cd2174c0650a4e01f4032833b05d214ec5e5433b8a8a14fc5e342e980ca2f4403e8d14850f36a46c883971b6509360328a0d00fa2992117c2fb000a0ba4316864905f607140028417045d04ee16482cf1e5101f603e87a114020194143407d80fa019423b87a104f901f640287a1080600e4032807d16f204ec93e844c827707141dc81cb007211dc032842f08ea3074102833b12be2dac09d800d0bba077699186e30dca07e489b407d838a0f7c1dc81cb007211dc032842f086611d42098c1d067607744fd807d089a57cc126836b103e4bb4589424da16a4cd40b7824d2252317c1c088d6889b019401c813b8f3a2dda079c0f3027501f619d81c507be113401c8065151a16ec417883324a22fb494d954114fe2dc4af98b7720d20c8403e4433838a0f7c2269090880711dc0328c1d0e7607141ef816b089a10bc19d8801091220bc2f5925117da22d44ad94f6838b01940e28445098107162e884990aa206b42fd87a1088a100c523842f100a03140e287d324a2552c5008c8526a632f2201c7a1088a0dc43d084452a9611143d084330aa2039c24c84450f42280465e816b035a17ec006842f24fa1124208930d02c612a43ef853f0a8a3a846648cc7038a12ec05e84028d831fcc28b45d181ce15463d08445167912660328ba9088a1e845d1412182162a1c59e83e3168d03960db849881bf078c07281210aa2037c3758749263d15460e781e28243078c0e78121118106d6741865c81cb13dc2a880e506d206d42e846bd8db21b6c5588d1483c757d462881e301ce1af20f1cc51050e2d640f1830587d233320f1c28718a233346918b591a8220140db83470fe6161c1b481e309b634540a9815d0db624e4376833f2066403c14a82971d024c94182903c8d7b1e845ab428780720a1a19ac33516d614ec5b143358a8a14fc5af41e38c36078c68d40e38a720cd206fc0df01c61b042e8c60d103a08540118093009a144a218c6430b4d0c6621784310c450a4e2b2872f0b9e12dc894831905260e2215dc2bb0ba116d615d85b481a70aec0694587857651ba107c2bb041d08ce15d8232891f0aec24744d98576161a03fc4d900fd0cd619a807e86b30aec1ac409d8576027235cc2bb17e5016e15d805a84b70aec12d40f9857603e21c0c2bb07011ade15d89808d630aec98e41e78576079a05fc2bb017d0f2615d83c88d5b0aec6ce431f85760c7a355c2bb27411aa615d91f88d4b0aec5c2465d85761972351c2bb1081195e15d86568d3353ec03f4695857628aa347c2bb13250dfe15d837e8d1b0aec617468b857653e2342c2bb1721151e15d85468cb30aec9e5464b8576568221cc2bb0871192615d88208c8b0aec4c64643857656e205dc2bb0175190615d875a8c7f0aeca43463b8576527a31cc2bb284118ce15d942e8c630aec9b3462f85764d02315c2bb2719189e15d88a28a0b0aec282460f8576210a302c2bb0c950c0e181807e85f30be403f422d845a01fa300c2bb11350bd617a807e85ef0bdc03f431385760c4a11bc2bb046d0dae15d836a85730aec15c45e7aa5a01fa2f2d27500ca1cbc49193da8bc305f498145d1a63a009405845bb886255ea0eec44b03b916d644d8387007e49c2069c72301a608ec05784288b1f00042c782bf057a374a2c7ce17058a371a2c5d28300fe57dc2bec281086e1102113c227168115de0628a530f1e29422bacf0905b23c522b3c5670a87150c16b82bf1cc1159e2ba82d70596159a2bacd65057e3cdc0c38ef08acf45440c38ff28aa73d4c165915a8a87398c1658ea68a83111494187a28a7b4a0c4fc4533800a4152297cb7f000a41541d189c483cb033c0f2449f893e433c86f838f21a114b616384ce83e307c41c682168a532ea4675845b1981127624e90a3209a0b5483d448b932e122a26cc99729690d164cb83448143265c050420d932e0832258c997133912664cb84d882e7265c0b94403932e249a1ffc9972bc106364cb818c8757265c2584393932e4a62042c99701090c564cb83148713265c99e4083932e020a1bec9972c0109be4cb837c849f265c1274087932e021a136c997126109a64cb92b484c7265c351423b932e08ea0f2c99703c9095e4cb86a484ab265c58f41f9932e3b4a0f9c99717c5068e4cb86488047265c011416583e6118c24c408b81160d9c12b408b81164eb40d18b13275a4a0c201816483470594222928303f220341ad83930756315c1d4417988261044411408ba50601fc045821f02c9022e4cb928300fe022c0bc81f90bba24340d0930704be09540d3816f249209b4222888104c616ac0c789351d3600340b280f907fe458c0d1838905964342131c2630a52010c13482e3220a43241378e9c84c70b7c2968ec504c63a8a296c27b04ca4502294c9970a5e14cc13791050a5a0b3429490d08a67265c86482e3059a068c29490be8a5f265c74e82e3059a068c74a8529843251c2136c847146909a60d182df1cda09ec7b141a39cbe3c5c1378f1e831f165c2d281a682f3059422293ad2506063c27e82808127265c1ff408b84ae049c22281f9250601fc0458c750611022e4cb826904ae2a8c12f809303461ac4099929f088a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4643806f032e350a0bdc1c5036e2cb424a80e708c6323432a81f726d605ea1e8c399092905ee1ac817b08510e663cd8c8f24ae1e54648436380721e845a08363001a071401c879d16860c5c99185d50eea1aec51081f886c700e43cb8b4481072fac21a808286a712140074329888a14f2193c46906150a3e1fb828e84c316f41304315885e0c9a17ec0bb14e50bae15c8a728437086c38b81a2853f003418a41ff8a760bf20f4cd0f00722d92010c021004501a60348022836b019443789b702ba051c0f4406d80da281208bcbd9022e434416f916a822f0b141669104813706d435481c50c4e1dbc08b809b01760d8a04dc1170bea17b42f8809b0e4e1dbc21c8671042a18141a9825107fd045e04d876f036a045c35484390c4e07fc302841906a61d0c61b828d0ed107fe0e2836303fe106c2fb8e31071a369a0ffce2f071a369204dc1b5022e1aa40e28065085e189c38e876f03fe0d8c1fa809b088a0a3c0668d2104f22d6c5e186b7035a496c68e41ff887219c410a87170c0a106420893090aca1a542cc859f06be0ffa0dac1170d5210e40e286270ce2085436481b5053e0e6438b86050832094417593090aca07fc34a42eb8ce21b2408b8627038a1aa40da829f0e2e08541cc84390c0a094414683d108321da42cb81ff8b320ffa0dac6410012105c3648439038a189c19481b50c8210e401f81ff054906d6209811707ea1b2404d86410012105c17581c500ca189c3388215088a033435b936f068a06d41478b5b0d4633dc68e82791a4a054c5e1845b1fe10fd63208009082e104c25f82b90d2a4dba04dc6410012105c21c81c50c4e026c194c28d03690bae11e82eb0731026e20b8117082607141fb83e500ca10bc1ea84450652026c5a386b7175e194c67943998d92045c35481c50c4e19c414f8605082252041a9869526110d4e31387170ce2190400584110c0a52042da8439007e0a943ae86a707de16942d7817d0fe6111434a84c10aa10bae364864101762bca147c03907be2d3a13ccb5b01ce34820ffc6410d9210e410a872704c61b1457941178d521dbc4bb828f03fe045c24741ff9ada220c71e41b58c62126208ec35306aa024a08bc76f08361aa44bb40e9838a03a478d86651e960e2c20b8f4881d3189c77981c501d21c5c7a4838d1e9503a67aa86410c4e3bcc0058671038a3d2c1c68f490c0a11142088f4f08fe1c047a986a329021a542da8274813b11c404e40e587ee0f9404dccf501ce2d1a049ca6501ce27ca01ec03907ee0fd4547401180220e3c26789c100ca25c40ae8093007a49cc03b80cc807b270403284cf00220e3c04981b7007a137c105809b026a44f49cd409b938201941058971099e00441c7809305fe00f40db89c100ca25c426f80e50136007c08e86431a8103961c7800d1b5e07fc28c811f21be012c20980e48127081482b403d899e25c426f89c1001a2e741bd815d280a482c15d952b091611f4280928b09ca03a42ce92e705d10046267897114e6004401e8117012604948244117822e06d401e801114e6133c4e0806512e2007c6d6841320921a1413c888a823b047401941b5899e00444b8819b209100f626789c10c5a133c008803d025e412201ec011099e27044b8904900ca11d2008c4cf007a004431689c0802306d401e801114e625c404d82bb272a02ec28a41b5807a133c4e0862d007a133c53981b501364e540949048836b29cc4e084df0826106c0da4117888a270201ec4cf002200f407440938d6225e417f80af105a143c9c8403d8e1e1882008c2eb09be25c45398011022e133c0498e971f2a0e6407b84c913820194249848d17423ab401e42eb812604d426790488127270426f897114e60044267801f1b5a106c89e4011801a0bac09580110a0216ec04942eb8d6225e417f850b1059045e53982eb173a045c31742eb899e19fc3108a730a561a14175467f94e6133c4e081230c5a0c42295c52b024619fc5ce862e8cff27049ca809b0c5b124c824452b803e14349c844cf94e6130e1c583a509be270426184cf0c420b5415e91d122ce106c20444cf93820e2c1d284c909264232264c09b0ee1130e1c583a509be0e6429682e122ce03e48e8448989120e941c58e34891337941c78dcc8733133c244411d8cc2003425b84a9094e0e4c13181a30eca4b7c34194950a55026e4b889b709c204741cc8065001a026c6a084c3095219fc1c4409b8cc200344438ed90346026c35d9322873314e4032800d0e9e35041b5860b2a06221c12b84a70d7610543c4411d823a46ec3ac87550716448a08ec033013726dc0328d410c1614e421789710296138407c840f03aa2d6c65f81b11a4233dc5e184571209017672183991ba1016e84f8f1105ba414202bc355099203d40c184f70a9e016c02b811d0135015e02b805c8c1304643de9251103222da2f0d4f1184e06922e8d3e118ae45f22ddc1450bed15460e2855104ea3f643848fca8aa3019401c807d0f422c12260c065040a05d410385b30bda182417484c10256145a260ce1f0e12395a24cc4990982466c8c6838d201913062608551071a403c379900a8aa34664379919c8983463c379918a8933126437b8705207a472c1c691e08933477c24c838d20761bec81f4499a3921bec8e744899e3a0e3c79744758336082a226c1f30f09) (ReplayFast.packedGroup 6 0x22fc4ea89fd13f61754535867300ca3ac44f389f7126a27d44f78167063600ac22789e8803b307c3c7800314e6003400e860700ca3ac40168a5113c629b421b85c7008e286c2b2895324ea306c2e581f70a6e14242a7831b141e15fc537816705fe0dec36d84b901d6064452d84610056287c12880f9064a2902023c77b0f1e000c01689e314a205345398437003a01942b6815d008e283c0fb861d0a9e29bc36d8e7a808f29cc3c7802d14a210dc00189e3258607ba016cc1f0d9a1b4c539801d1d620194303800d0006175453585e51f6624d41c9867314360574957871d005a275c4ef89db035a16e4357402d801a29cc32d8863247e00b452484af14961f5450a402d829e16f421b88af1b3e06ac89e401d8f2a0074539402b87f207fa001ca730f2a000c9d6801d87d6293a001c795275a27ea000c565000610f400e802b0002298c13a400180560114016812900020194023820a800300ac17b801d00020b0c8e24001805600b409482f7122e011463680a502160b3491b8000821700ac6368917003a000c2b280891132395471e8e591ab2369426a818715cd02960018565011222647238d5117be392426a8ae6805b00742b28089113217c4288818f005615942b5812d29d600ac17b8045003a000c0c78565045a48dc280402b8aca022444c8213003b00742cb8cc32542165c015401d803a350417c85a30b2e029200ec0030aca08542d18597299600d43b488590c361e845b84003805a000c5518b9f176e19b417c86010216124c2d185970c961dbc3b380650aca022444c82150be215a46a094cb04aa00742894069826a0c42016c003154600b48e28069045e08c46af8d911a8e36dc6da81bd030e1214543423180d2000c1178aa3005a47142d1859724aa4aec0078d5f1b22351c6da81bd030e0d92117cbb7000501a600182f9042a01a4022812901a61244188406980060be40cb802d00060be43368565011222642b485a30b2e00040348733014b192c3b4406995d60b2c6bb80a51ab500b6001863b05f1000e2b2856b2a0a1dd401680690aca022444c85690ad6168c2d282f50006105c208838700020f7416782891aee356c21c80a58ade3602016c0690aca022444c85690ad6168c2d2802d014a0e1c3ba83ef05122ca2034c5f10aca022444c8517042a17cc02282f7004a08bc118800308560b9c057854700d108c6012822f238a245c2b280891132168c2d28e551c7a369471780a51cb2356433884d5030e0f041ed82311be50b0e3138776845f1ec417b400380ca298c11791c50926000a118c3bb15a9025e3f982f48113022404b87f31009025e04b862282bf16842cb855b2965025e3f98089842a15942b585a10b2e08c42ad855914e60c0c0228bb70d5212cc324866709de02243d880970046057c0578001058610f410582868587029416184cc860729cc10a85f10ad216842cb85170c7e18ac01f84ef0d9a095a13ad48f0eed08c62f885a10b2e144428984eb09d218e4181422d887a2b7c01c8a8a821715941168231009a0124085843d09be15942b485a30b2e1ccc3b482970136126a085c049008a063c2b28d5f1a8e36d46c88187021636dc0de839f0731042e0e28275007201f4085927314f90a1e1438bb709410a1e6d48499038a00941438d91082e0ebc0028dbf0ede36f224cc53d093220ec0004499893236da29ec53d09430bbc0028dbc87a30f4416584a0899718bc86a82dd0b7513165d6879517510b4e2da832e8147028c55384c505a60b048c8838d233d0b4e05186091ec90af616984cb058e0af46b5462f89ce0b2c2dd462d8c5a0b1c1658fe68c5b3fe416e8fde8c43320416082d722e1182605188eb071a3d7a2f6cc81057e3cf2234cf4108d23db22ddc4e71e760b1479145b59ad20b446b045538ea61d543ac9122894745cc25191a4875b22cc1d682cb058a3cb22a8c0390f4227ea29ecdbd1b520b7c6db43d187a23d82295d1191eea0b748f4451589ae134c7bc450ba11e41a41658f0a8a0300148f144e58176065c36044df9b7236442b78dbe899f133c29d854519b9133e66a853f19a51326837909f058a4142260d0531e260b7485040698b4a16842b58068897f001485b432d865a125224cc2c51b51004e5ed801305961262250d0d11e6e0b748b444959dc63b841628ee687eb29cc1fa875917b50fd6539849507e912661628f28892b29cc16e82cb289512360328774891702eca264475986e185a235c46b086b10d416b82cb0aa61d648a8446b88d623fc16093b722e910d621a8f4b057e3cda21ac4350eb211a615f8f52886b1d647a043f58eb23ca41628f4087a33cdc1628f1e87330d8c59e401380263d02159c6bf05d50aae2508b9a81b7035c06d8ba484670aac189800b056500ee01d80430341077e41d8c1e832f077c1e4417b84660762086c10d146e0f4464683632bee3212086ca73038a0e640868b93092a118c0fb8496821b0d541b18c850732043405e8eb1275a321c55d854900de059c08786090f82322494d93af163a172c516410d832e03d40e2817b17260f4464683f503b20c44596847b03fa3ac455d8c8702ce152408693c90a9e32221fac17b17260f4464680bf19162cb424a93ad255e289455d439987a232320cbcb2d092a0e646468607018a03d40e293ad0eea3ac455d83c91076)) (q (ReplayFast.packedGroup 6 0x61c08e80c5026e1d84348813f11221c4436e8ca0827f00e40c3808d00d60264138802f038a0d1c1b98d1a826f165c2ee8409227a057477e41198ee607140468039013201ac138802f068e346c0a987710d9206dc0788d230d7a078c1b48d150972046427a84ff0a0e146c40c888f026e2c3c26d815d06763fa477e8417058e3fea09bc697069e1c4208cc06b011a026413881e30072348c35e802f0d9a0a843698393036e0714306946504d2100c01a869f1bbe087c58740f18072023404c806b04e200bc07885270a4213dcaf88a9681e30a84078409980d600e4073828280d700e4017806b023217ec4d987950e5e16040a5809915ca170c09f86130a8a04da09fc8731d424a5c99d4099805e01ac08c89b30f2a00e404c8137aaea344204cc1190072023403589b3005e08d4ac085bf0a8a026208cc06b011a00e401782a11a36173c397811922761dc4366839325bd046601c808d00d6346c03b802e81330d0449c406b811a00e4035879501320fa4668406b811a00bc09b872d0e3a01ac2b681cb0072348c6668ae10bba046467a81750e8615c4539832b07de1dbc1c1891104b604fc1358c5b04b104fe0a985fd007234342dc857310ce1f6c1ab86f50281046601c8ccd07d210bc08c4137811a01ac01c802f0ee610bc0e280991a462b84063827d023306b4af14099838a054c217806b0bfa00e4017933b0b6e1e543eb8ea115ca49ac43985dd078a184c252854b0a7e15140c38d1903763442035c56d035a072c0468039005e060c0a7820500d61dcc21781c5114e02642c1815d07c60fe41d28449161e3f14019828d153e560452c406b8396060c1028167029e17f40d680390e3a07bc32d88cb25d610bc42e8867030e01ac92887db12aa57ac06a80bd026e14dc2fc830481e3102c2ec87650e7a0e2206cc54901b2137437f86f90bbe0462046c0f1005e00e404693e3030e04fc0cc815319a229cc1a1803917463ecc29b85d5018a0d549d78cc90db612f20ccc3430baa00e45df8ccb046210dc0e48198846300e43234199a75e344a09fc039011a4f8c0c38343005e3ecc29b80f10baa06641188bbf1a3e4ebc09f8d1284630d0c2fe85b9062e1c742b988670fb629cc0cfc039018a0ec40e081ad1745066601785d51f663ac4046834300724f8c0c385371a2203ec9d7813f1a110236046802f033203c4087815d247a08047d980650c0e06dc5398775227a10dc6cf408d805e066401c81871d6217546638ac7275e33240468c848333288c017410f807206641804013875a1be400940f18bca00ba04fc2af1bc1015e2e3806f0bbe20d2017c057046203c404f80391a4a350408780bd005e007406285391d6212040cf82611a2d00be08780bd00ae350404f8039005e345c2ab86170b3649d430e8be500ca23142408699251a48e43198899023e19d4054402f80ae08c4078809f007235045f2819f0b8e349430184b9128a57d42e58bc3005e059c0d68563062e1c7432d885d24a221a43be884c821f015c11880f11a82027c01c8d25021e216493a82410aba061a120cd41013e015c01c8d25046203c4087885924ea09042a78d16848308c404f8d4100ae00e412080f084c30234651410f821e3ac40f4410f829e17f418b871d0cb6218c433923f0f860adc3ed8261003a15240378b1d021e1c34ad44261807257d45e181ad038108c604f80391a82175c30b853700ae34949f1801d06862f0c9d78d17027f036409f87bd1595027e02b81a916b6015e3c7874f1a821e7402b86931d62344202bca730e9e35043ce878f16ba015c0c393e30aba57d45729275178a347c200823080af1e3c3ce8b5d0e9e3504758819f0b8a03141aa854900ae2b942eb8343275e2f1468c809f0979015e2a48355018a015c037810f0bbe3462126c65b244657aa118c8fb19da1e5c667422d8996139a114c5b10b3a1ae435881a48127024c52a822914ce08b43cd824c845b024c5048a6702d627cc116934b0fc221ac3b9871d046217142e08a5f1d622992118ca6714521a4c1ec8eb114bd08be3c4927b0d7607ca116c0931412115c51d4229830e2954023927d14ca1124af98a1b0b6e27cc0498153141205ac48288cd085e10dc38e85e68127061c114809313e6011c5338343045908a600e8a690452101452a4229812611c403284e3036e0ee42b2952b045108b60158a1b148e1004504809300560c5c38e8c3b14022952109c31b0ee907fe31085ec83c314ac0f082e305be3c8a0f0cb97221506461e889b4831306241f983f707be302a0c4c3fb18260f94604413ba1b204ec8904187803a29a2085d0d7059e3c9a03dc06500f6040430e81290621040692a859d0e9212349d78593290502967728ee7057e3b8a050c473202501b614d8768808f123400685d50e7e1da42ca93231db21aec050402d85a60cbc16b82dd1b8d00ae015801d09fa2792015c9dd0072275200ec01d00561dec0f0402b805600743cb85e51436291c01689dd068627cc08081ad062e1c747588a5f073a50a2016c01d0f2e291c01585e51436060c016815d0baa27cc0a88065036e0c5c3ba871d0e5a196c4338817056e098452a92d908da109cad1842906ea086c9f4844f0306285c1fc8189076601b413b8d99086500b60c1802b003a246a015c01d0f2e1e3c533401d8006307c3ca878f003a) (q (ReplayFast.packedGroup 6 0x17740e2806503261d0c2b883ef08da20142928195082e2874055869b0d720ab20cacc0f2811064e222876f27c2201420b8a1d0d1e050209bc09900da177400681c5026e022c0c9860b0e7e4fbc93e8785082a104c76c872f0ede077440287ad08720dac2b5814118be05e20c9c137011605fa0a1c14127220674355838b03f5000e0018466826f111409b814300ca576c046414381321dbc397806d00ca177434d94f1040e069c0a18c5f100a28744774137900a02640368c27038a111450e868d1346066c0e289a30ede0722039c07d00e609ca063cb5d168e116c57e40998bba44dc047c44502fd01b62ee81c5011e01b406392df006644a439e88d9034a0a6c14c8971082e0e1c00c880504520ab2036c08f088a01b404c8805038a0194655876f02f249f4046409980da023c2ee81c50f7249c40b7880527c2026c4d1876f0e125232036c445011e04642ee8065026e01b43dc8ca9238a16ac0b88297100a081c094876f0132064a036c4450bba01b439f817e826f30cc3a8408f826e023c2ee8065226e00cc894829b2426124c0464137811e1774397876f026e1c84047872f0bba04dc3b78119001a07e427c85170cde012c53a95af28b505fe032808c811f046400681950b4616a4047826f0eba1cbc0fc82a7009205fa137c1950e7a04640068388811f065439e8119001a023c1c485a90b46003439781f902ff05840a2817e832b29d42ee87650cde046400693db03f21dbc0ca8c5f004a010c137814504fa484c222827f02564c6a13fd40702fd09f6048819b2a5613e44558510832b17743b2876f14ea19bc0328195012254d20caca750bba1d9433793db181e09f40ca88050ede026c0a083830bfd09f66079307100a026c2ff40378a6200dc12a42778e561cc40d142758aca122a135c0a51f420b2c7d3426988d231e464a426184c209a416b82cb20c909a6b05907a84c3582478442599abe36c416b8db6811302e400485f704b602242b0825884bb0974851908105ae3c5212ec25d05c615d212ed07b05b63c3212dc5030a1213cc41f80891c4909660578c2c847700fc31f415582aa08ec7ee838d211908ee1c783a71f9903c632880f0846301240a041f182a62162085c10b154e0b3c17841eb83d603a20f2c00d082207920aad08307223f3a079c5dd02e21782073ca8701ce2b8201dc1c500ca0f1c13c83fd01ca1acc0f7401580ca5864402876f0cc6019401d80f30282350465f8ed92a0609142ed819302aa1e243c284150c9a00520c9c6250cc60714291815783e24e520aac00d032615ec0aa8157053e04d404341938ede0034399936f07ce0d142aa8415002903ce4028663047a026201dc8050cc608f404c88050ede198c11e806504820674129803b01e608f40e287ef071a4e4420c871708fa23cc39940f38256024414e86830ede198c11e800d01e61ccc1ff857b032503ce032872b197e08c201dc091001a020401d823b0962549c0794253840a2c32120c76f0cc6019409681291a8232fc76c9503048203345bf4241801a4cd4040803b0476005211ec5652a6508d63cd8b588463303c3d4815c841b1eb41f385650e6500560e382230c16003400a95af2a561eb410642238c1616bc2d685a1097625443c24147828e0886208946124f5085e03283c7038a05b40f7825304f107be1a88ae081d309fc07482c705c246120f5c3a5074e085a0f1c5a3013107264778c010d61071e2ed85cd02b906160e28065041606120ddc03d16b60ff45434199851e2d6c1f28b4682fb019401c807d160e1e7c138410b821623aa02ec48900b905b60e28065040a06120a5cb730072347202ec05d1c5504fe0d2812f24f104de4bc800d05f61ac40948446823b047416a82d9222904768fb82d12249042e0858f5f071a3d92085c3a707363d6205ac407016a0b8408540f189aa1532074cf4705923dfa05acf271efa0b2479f40ab816a02ac0a040c18f362d6a046c97b011a1e540358b5c8133106c247408d96b201ae0178039011a01ac04c82711a4603c438e872f1a3633342fe815314e610dc08e80c10e8605f496c846d18b60f7406a8d0d19424b9c11e85b9067e1b741ba857310ba219c40188170fb60ccc17283b48183047404680f1013200e40178ccd14e60cac3b7872f1a361c744d489a51a4601ac138827d19420cfc36e80c115c2136c09b81870622031404d94a90cae03a2060c4590e7610dc0a985fd0ac6180c2de865b02d20f8c4ac885d10ce0ddc1bc8bed116a21a440b87db02da0f2c3c0867b076e17ac3b682230442071c0608628826f29cc0468039013209f4650833f023a01ac138802f01e2333419581b70ede1cbc68d81530c1a046426d8cb503d6061c188825d08261044062809b01d237a435587ee823b01ac046809904e229cc01c802f01e233340db84370e5e346c0a985fd0e3a348c5878439069e087c08e827d07c20edc408881517da209c2b9858d0f96328208ec60d1a464b6465086dd06d643bc6e3843f0dd904662ee844e81e303c4035808d013209c430682a10072348c0178773038a046468685d914e606dc3b886d30d9a0e4c3b0869d0d4e0e241348b0f0b0e15a427f84f7043e345491986db223904665398773038a0234078806b013209c430682a10072348c01781b7068e1dc468d86c90da61b340a983930232) (ReplayFast.packedGroup 6 0x28042388189002a4fda00dc03500ea07143b8801f00ba13842044011888a00d403a801b033a004403282530c1a00f4176815d057606c403b803a807b00d400d807500ca094c0ce81c502f21fbc436805708fe06ec0a680e68037004403a81c50ede006c021802505da5014216805d009d006e3b78011038a019460b897102da26f40c2805703ca044c0e783c7042e50ea008c075006a0af444e8141038a019422282ad0ede0574008801b00ee10440a38755007a07bc61c8d2504f202dc22e8b30806b00d42228059016a039403a8065011a1014aed824481cb02d403a803500b2189422281c500ca01b46a0840503aa039413c40b5816a1114079806d00ca350403a803500b218941eb81c5197e12ac0c48091010203b4924814724f61e149ca841525b60e3c15180e90cc6005476c920928f6083205ac06501e601b42228d4100ea00d402c8625038a32fc25581890122047c09a80b5081e04dc0a3939507161c1c38590db1f3204ec1908291219104de03a803500b218940e281eb02ae040620893e124f605242ce81a481e701d401a8059088a0194102848280b303cc222803500ca04040db8137027e082c02c413f820211140328307011904de30682af057605dc937410181e6111401a8075038a019410280050a662dfc02c838b05da422a079c44500ca01b46a0844501e60c1c18840f394021114305806d006a01d40e28065285603b415d8771024e0204924878525b603cc0c48b7e81e7049c222807504820a8a076c03500b301d429781c4806b111403280f31a82182c01a876f01da00340e28cbf0332033402c810108221054238840f062213842618887094e024409b89210bb6088c12b813509e104de0328d4103aa540c2a98d211a1e2f0c1248cf682030034369822e81e700d43b781c500da12dc008841100ad00d6032808d0ede03b400680f300664c8c76c80350d761bac131952b083212a203ec06503aa01d40d8823500f903ce305876f00ea00340e286d30d9a07cc93d80f30202104424f4101838a1044270804f0a5903ce366800d0da607cc3c2927b00ca182c3b781c51b9e32fc20a89bd00b244f4a9589512202071c19a40ed888a0daa060c0651a4201b457040bf80ea317c118816080fb2c1c03e8b5a813f1aa45db877080eb01d440240858e860ac203ac0750826182c0f1927a80eb11142098057095901a60ea81f10131015e93e817e807f403480382df1fc100ae18b80650eea1cb4006802b007e3ecc2ea801300ca181c35f855d01b62874189813e807f3ecc286848c805700ac7d98065007e14340d786a90ef100fe7d9802b0026083a015c02b002648f40348fb28057019449a800d0baa05ec185844f0635004e03a923d0026040419b8075091a02fc04f83390c3a153c29b8953275a057430c843d00260404afb8a730aee00ac46e8ace80570404afb80c10f1e2b4466c8ce12592015a009d3ad0056004c03a895301e605740da924d062900ae5398013086e01d44a980f3020200341c0860106261924004800b007e10f40b78085077a05441e182cb1dd5004e03a895301e60404afb8a73001a019404f813700260e0430083130cb2001c004800b087a02143d3802b18ca2f2466f88c501d9004e09b807512a603cc0808a7300ca05c49b78733091a1874758863709fe153c58888ad0dce004c210849682e3019403a81710c3a14249d68953048d05c6032807514e60c2409bc075091a02fe286861c813f0f3403ac13700ca307c0fe80750b96185c284857f05fe027c53980bf0566076209bc1f703fa01d42e58617183e14242bf837b020257dc9d782ff01d6027c53980bf00ca12441e486ed045a0eb43bf81370662125209bc0750b96307c9d7810100ca027c53980bf03fa185c284857f05fe0f2437683ad14161244116877f03221794afb80c50aee00ac1fe8a7a813f01d40fe95f714e61a3c04f407580ea04dc0b7c0f314e61924272413781e629cc03a864900ca1fcc18b81370c2a175428993090bea10aa09bc31701e629cc03a831300ca1dd43668eb10c02002c00381fd03ee003430393af01b608f439993090c6e1c5426385b3084a11840c040db889e07e2050cfed1ffe0b148164075a55e04dc24880f300ca01d47589337091a14347d987330e2e110a03aceb103fa0574079806500ea08f49b78733115a1c5c050810114e6019430387250cba23140c883ad07ea30aa03ac137092207f40ae81f701e60404afb8a7300ca181c2ea867302de1bd40b8869f032602841ea80db084a01d407c40db821a03bc0f082ab01b60a2a0c9c00d0e2e0c6c2464171826e29ccafb93cc82df00343b489350e82084a09bca7300ca181c60f813703b204fe01680f8826f307c75892af14e601941b6850d0baa22b411c40f38da61232063c0bb04cd030600e8a528157172c032860712061a540f3831103b102660608b5880e721640a58b710f3e186a036c5dd00da026403981750bc202ac09b80650e5e1dbc22280c7082e10440a082a912e6504a063c06d088a026439785dd00e605d42b88743100a0fbc50e8195027d01ce0558137013201b42ee8c5727c2105c208800b02de49f4a42872f0ede11140c98805027e0714032886d0fde01cc0638153072d02ae0558137013206cc0f685d0815701b422280990ede1cbc09b80f302e2)))) (q (q (ReplayFast.packedGroup 6 0xac0174003800a00540068a730026019436686d300424abc38e839500461104262958d072607e40d6843d004e00a4045800327de046420580c50d2219f43408c0319aa15242dc8071069a03643de87c119ba49443f284f70a6a56a49824029800a2b340ae824d029e18b2011c01307090086002801500ca004c0068a7306560a04ac68935255e0e5418d80211c9a07642c788b100461434204947918c2107c3878a9280430014009832b081a11dc30d828100422de4014808b06ce05741138b13069618b4050821f0dda1a1c77684f7278500a69e6800500260464101815d07510086002871d00260cac140835b0f2a2d44a8e8365011604649e6401589fa00145398015035e1b343698021000a0764067800d03e606bc286858f0f0a12c43758ed9015100860028069002a06bc0ec850d14e60844014401594e6003400a803713960084070836306e100860028a730c1601dc00a89cb00ea003401b802108f600140c4809100b2315203ac0050322045c0938058806f00dc1b54059819e032c0d0818f053e05142044037800a01d200aca7306220014539805900ee0054010800d00fa049c09681150a0e143c264801b00f64c8c49a836b006e48842938319099d01ee0669069058a412a03bc0050b4e0164103800500b20034539820500ee17741be836a80ef001408f8a73025204d49e4802100b2081403d8077032101ee07083630a8a14fcaa28cc680ef0014195819880b300140108a73005601ec18893e3019a0642010c005139629cc1b5802100b201f2010c9cb00ee251401088f880ef001453989cb00ee2f4c18640778b3e003403b859f14e60dac237835e80fb001423d40758bba0df2010c00514e60dac0ba89cb001a00841288075061a01de18d846f014d01d6002836b00b3033c127402194e60dac4e580910e96003402c81290196033c0d08081004101660028a7306d61d2c4e5809105460c343668ed9000a0dac0ba83db01220a8c02c877280db4ca4a9f4069800a169a032c0050ee9017626993e52b310166331821a80af001493a800e809f00142b2860b0eea03e40554043800a10c200fc0430c16013c02b8207050e02c43528311005220ec00f4057836e22f402b952b06fd013e00284310086081c305800506220964002831104c203e412e4043800a010c2eb94730c2e1dd42868035800a0c5c3ba8669006a00143ba860b275e001401c831113a603bc07c80a504d6031419f89ec808700143058043009e072c1008211257653d43ba859709160c44286826080af001423885a50b461914989404f800a010c023803914020c5c218871d04022a545e18baf12a60fc40b486ef0221010e002820b0086027402b82710a9617ec01c8a95261621cc750804e80af00e4021805715c2152c01c805715c217ec0d68043018a19dc55e40578072015c02e8059029a333202ec0050b7a172468d883d1a41016602b804300b2015c02180c500721ebc6504059807201641d88ccc80b3059c3e987d724a24a6c4aa80ff0315015e0b381ad008603142fd85c300ae0704843888d0fae03fc9ae4057800a00e40a7814d199620f41b8404f80722e8c0a6819e8087010c01c8a010126291a021c4fd0aa227ca01ec6310d120632011c0050c4e008c0ec802d284603e201dc28106561102011c62700461ac400280af015a39342c784088047189c41d8005019614342878e4d0b1e31842048145055e022c9f18043187e07540618023010e0c7c2934035805608f2014c207005100ce00293cf000a26b40078279178600cc31a8b5b006a347403f8437199d00d613c8bc3006600f401d8034807b00145e18b5b035a20dc6a0874b19ee05ac2d68d210f1211240b185370a7e4c5cab64033800a35044d681f30f0a348401d80351a3a306c01982550b1218445ad8ca32ada06b4a67403b82d632fc67b40359a4216dc6a0927b08921c7466788cd16b500ce4d681f304ee49ec3c286e50892328caa3956c8053001462e401f800a081c24e401b800a003a00ac00518a900463bc800580ca0014222808c800b201400a80110a7218ec3b7863f00162edc0028075038a08840514015800a004404d8770800b11140bf801105ea182c01a864b012e0004531821d001a0714032842f14020c1c002863b0cda1dbc11780330b0a104420a840f02fa007c039888700fa05542538135040a068c22684ed03061b9400a82e9273a1d6481a400580220bd403a81c5000a1fd4594868b0466042a002c01105ea192c04b8a6300ea019412f8289003608140028029097e2dfc83190ad0eb203c200dc011006a025c00d8129026a146200dc06d02fa006c032840f0306004417a864b012e298c9ba81a1002a189cb06403580220c4417a4025aa561bb200fc1c500ca01a200dc065013100565e180c119ee09240f44011900a00340328445002a00443b886d3045e0232008c015088a0044036803500ea0714032876f033a0504436847f0036168c2b2802524f650ec3f781530f31006e03a80350ede05040ce8011001a071400d85f5083206e49c8838d0fde050c06480bf08f205ca00dc075006a1dbc0a0819d002a1114008806d038a10b4047860b1402051c93d80b1031204040488228802b1114008803500ea07140328411082a006c3b7819d028205e4012814301960234222806d038a) (q (ReplayFast.packedGroup 6 0x33bc5008486802b002c00c80148047013c29c4015801600546858001039603d41e740158016005406b8b530bfa008c56d85bd12aa053c46587e103b64a6c76e83a1198d008e005801980020064687804700d62d4a00cc0010bae002c00c8d1116a6072c07a800100160194539836d00690066005874f0ef600ba00ac00b1935004e053808f09a60332008c00b0669003e005820502f1000600580111a8229cc03280ff01c21b3400681f30f0a004c0008003002a136413b823b0d120a9400580111a8203fc03286cd001a07cc3c2801514e6000400180e10d521adc009831103aa003c06f8205004d005600580111a8229cc00680e100320c44207800100060dac98480150bea06ac31380130e3a010c0ea8099001e01cc01980bd28560454011824d266a00dc56e80dd152900ce00580111a8229cc000800301fe006407080650d9a003418881f3004b00943c2402782ae1d640a9402584121fcc03340198022000400180e1002629cc00d81d5001e03bc21a401580fe000600580130022350407f80650d9a00340f9878524f629cc305801b017600f4020827510760ae42b58009000200b41b5831102be0054121813503aa02640ad8045037a357a000c00b0022350453980650d9a03fc00681f3057200243c2927b084209b405d80411076182c01e8013046e096c0008089054a4e940bd4013801600446a080ff00ca1b3400681f324f629cc3058ed900b215a42458a730036000c077864b002605140b695248027002c0088d4114e6019436680e11db20034001863f000e03fc10d950300fe02641d5801e802329cc005801b02760234006927d264657cc032831b01c23b6434480431402004421080bb186e2882008c00b0e9e000c31d87f30c5608ec354825f023208140a980850596055c775810f0241003e019800b8026004400581df00320044007854106ce050a00ccbb7002313f40078013011629cc60f86cd00060ae4004801902b2006c031801105020d94ac6831d07090046539800f002600fc60f80030d9a0ae400c808b0012056441d801b00c631440de80110aca357c21e80270922053c6ba835d157d00460098c1f001e29cc001883b0d9a0ae405c8009043203e42588025022200444d5958d004d018e41d804501f2357416e8d94808b356c16e8d92807f00fc0b2800e807f011453993b1027e006c232800f0116162c1b2958d02ba10f40a880630182045c01f860f0dfe0472031ca7300ab1b3400183d305d600b40858eb4808b29cc9d8846108ca003c045810d067e006c22083852b1a057421e802700aa2b3466083ed029e300c022803e80ab10f45398437004e13140348579159900462be801a801f01940098063001e29cc00880552a32510c232846300064fa46c18ba1050208fc062885680ab0044031800f14e61b4c3668003255e015417e823d01564ec4085944c8157000c5398491015617bc32e405580aa4aba03ec5a50cb9015600886d30d9a086c007800314e6141420e87170e6606fc1018055070e00641e44063801e012641d8002802300440078065008b29cc366800304324abc06d85970b3203e2008ca73279a003c5398011008a00b408593b1091629ca022c011007720ec03240118006003e0228a73001e02b4352400f808a0bbc007803b08c229cc03f86050021003e022803b1076118453986a5015a29cc007807e808b004c005403b8026002c022821501a629ca007c605255d002e0058215052600ea005c00f14e61ec400d864b0fe615040a6825f06ce0a24024800b028251dc031807d007612443a78ca902a6055c04282cb1dd63b7c782839f064228b2042d06d20b203c4742406394e6065c032400b94e60534024800b0012018c0cb8423083a00440a380852611018e0a4803b027632a446d8386800b0014031417b800a096201fc005007d05e6002826082ef00145f34175800a0cb20b9c00504d100b6002802c823b001408e4171800a128a0b7c00503fd05b6002835282c70014260405b800a016a0b0c00508d5034e00280d282af00142854155800a0bca0a9c0051465053600286ac829300141ca4147800a0d620a2c00506dd050e0028326828300149be413f800a0caa09dc005126903f600280fc826f0014185412d800a585208bc005061d04460028d7e82170014a114101800a4f2207fc005279d03ce00281d881df001462740ed800a3cc2074c0051ae5039e0028d7081cb00147b940e1800a1dca06cc0051ed1033e0029170819b00148d140cb800a3dc2064c0051e41030e002910c818300140d740bf800a3be205bc0051eb502d60028e16816300146a840af800a354a055c005084d02a600291f0814f00148d240a5800a3daa051c0051cc902860028f0c813b0014887409b800a3b2a04bc0051d11024e0028f4c811f00147594087800a3e5a040c0051dcd01fe002842a80fb0014212407b800a3ce203bc00522d101d60028ea880e300147b0400f94e6307c31f800b00121b34007832911625262007c0050a82510c5398c1f0c7e0024366863b0476097c3f98215001e4abc159856703fe150c01d893503f2098c08c8269236e03d44c14069877e009c294403b800a29cc27e803a80b30014109403794623e32014c20500f9005604882a2800729cc00a8003004300840464023819e4f0c2d084b08043) (ReplayFast.packedGroup 6 0x30dc35f93e9007a00dc10c8133025e0a5404a80910c3e002c306807d010500460028011001e0b2c5c1401181523dec1659180801b00dc03286d3001a005c29b80110bea00047d992c724ea04a47128513009a000c210822f0065004629b801109ee11d40004011802e038436685370022181c7d9861708ea006c93a859d09f600740128038803b005c00885371f6600ca00dc0310811005e00085372601003e7bb8e691ef613b401440099af20b740e14007a36213548da4005800e005c004800f122e00fc002400f801e000a00bc017006a0084016801b010e03dc00e80070082005c01a8021005a006c04380f7003a0024061809d09a6011a00dc045001f003c00480230035011600b82c7006a011413d8076808b005c01a8021005a05d407b801d058e0024067865f12c6001c02e8101026a04b2010c065000e4fa400b802d006e047c09640178012001c00b808100421dac0224021800e005c0408009004201160028123006d008601a802d019203b4132805300ca001c00b808127d201ec00480d90cbe258c02280cb0cf20c8c12587f70fd608ac038896b07460e2c07280bf016e315ca5f8020808b00dc33e928d0b25005e003801701ea00da00bc007003a011401a802d001203640328963000e001405284d3002a198402880d501ce03a401e828504be1a9c0768079002e1ecca0680ca808b04d4050402d8012001c007802d000a0a5c00d8fb3087500d6007804502aa05dc0048007006a26ec0024045808a0192020c1350081011605780b101f10106963801a806b04d404b400980ca142402b866b006a226425a800900730f2400140358072003e01b8007800e0194287801b001e01940248006801f0194003850d000e01944a18005001e1a8434f8013aa0600ca007c00500ca185c2e985d52971001e0328041006a001c09e8013008a003c0fa801a801f03cc44c86b724ea003a009c007006a004c023c0390029004e0b88013008e134c05182c100e9011e06c82c1019d011601c8006808300b4003403997ca006a01ac0070d0a04e4016c55d0035001e00e80fd00ca1a1400e80fd006a00e4032802d09fe006c30385590a9e03cc0bc8615008219b42fb80b303ae03ac15a805f000e018411b82a50eba52aa020c317003500e605a810301cd00d61aa808e805b00b401a80a7020a024a01ac10902060292016c08f0136041c051400589da001400a400b802a049c08d8133025e18f414d81630016016c34980bb0022009c29883610b360772014c4d50029007e079810b005a03e200ec01d006a007c020401d8072000400e89ff008e00a200fc01f14e500a63ce80268017002c014401f8016007a010c00b0041010e0058c7e8083002c0c3403f8016083a01ec00b06d500de0058310806b002c4f9402f80160842013c00b007a00e401a8a8f0002009c01b8b37005e010407092190e3a005400c8b07007e27f42ab9275029621f41b1403f869203d42a4803e808300f401c8b3708a6112c0218b7a807f002c0e5845101ae080422a943f00de005201ac0010bae009c9d78036804f00f401c8b370082009c01a845101ba14fc36f851f03a607442f185910bd24852013c045007e00f401c8b370082156400a802702d6010a022c03d007206a201fc03d00722cdc0208045253e2a3c0b38027007d0116005804103960842021ca01169d010601e8039160e00640d4403d801600f45e18019005d00f60058041006e328c36f800b008200dc65180dd16b606b40218537007a299c02280350abe005422f92f110b633dc3f38871009501160d685fb0a3e07342c685910f9e184a021c00b005e002c0208037007a299c6518b5b0002185c30e8be50b3a07d400a8bc3097206b429d94ce8083002c01e8a670002155c0208b5b00862f0c94f804515c5012e5008d24808b155c27b89670c2e166c29880d502262554289864f0fbd0106000800b007a299c02080150aaa49d40a540418016052c005803d14ce0104571822500010106005804500862f0c01e8a6719462d6c0208d2508ba1d8c02580348083002c2e3804500862f0c6518b5b009e010401a404f801600f4533804b8aae49d2022c00b009e011429b803d14ce2d6c94f927515c6052c0a7802f0a6e49d4385870f09ee259c30b88c50b361b94298811f022653742898e252972012c805404f808a00542a28034808b0004005803d17ca299a021c00b007a299c45d8278807b00f400040418682010a01ec00b16b601ac005803d00322f0a01ec00b16b6328c01e80370dbe01040d68eb1002a4bc4021ca0119ed00f600580f5007a14740058b5b003201aa020c549007f3ac400a403d807a259c01b403d801603d465186190d6a4af400a86df11d22b8a01bc00b16da00e468b403580160cf2019c00b005d009e036845e80332bb400040158016009c0f48019002a00e45b380470001009e3ce801480331e5c00ac00b00322b6c00a80d127c60002011c55d018e038a00cc00b002a034400080191206342a00cc00b00020c5c38e801501a22d4c32d885d24a200646878047133e121c96280fa8033002c5a98001062e1c7432d885d24a2008c07d88e300324b12011c00b002a03440008961249500560058b5300d6002c00a8bbb00022d4c02381e9080a0c5c032834319de1c7456d83f102d21bbc0118d0a8033))) (q (ReplayFast.packedGroup 3 0xc2768015000e0afc004883b1706134426b8eaa801300140018007057e13b400a883b230245fc2698eae800f13b400a8009001a001c75c400d89a2135c75b400989da002400a400b80ca000c00f800117ca0034000855d002a000c7d99275004e2264349800a801b000430380650006005c0988fb30c2e009c2cb80f902c1002e002800b05ae00268da80091d75002e00785151cd5002626991b2800701940018eb10001000e01b80170012000c5518037026a04a43258015001a1fcc008400980761394032800b000a00dc0068009026a005e963800080130f2405c80bb0386002416e8d7b01f1002e05d83c90172) (q (ReplayFast.packedGroup 2 0xc02a400180ca000400280070a1a141c1b6861d005e40a42cb8042800b000c002801f022d0016003800505de1394002c0010056000c04f8001000a150c09b8eb1002a0024284816f09aa004c0b940098002001c0198019005d001e003800117ca00ac009400780ca002c287801700160494002812b00ca) (ReplayFast.packedGroup 0 0x29cc03280010476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35882 : (runProg 6 (evenMask 217) (s35882,get4 s35882 0) p35882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7225,(R u1 Z3 1)⟩,⟨(R Z824 u78 78),Z4769,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1431,(R Z5346 u90 90),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6418,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3794,(R Z7339 u16 16),Z172⟩,⟨Z1006,(R (R Z4907 u78 78) u87 87),Z1006,Z1006⟩,⟨(R u64 Z1634 64),Z5507,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2604 113),Z6761,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,(R Z4130 u78 78),(R Z7447 u92 92),Z363⟩,⟨Z1139,(R Z5066 u78 78),Z1139,Z1139⟩,⟨(R u102 Z1973 102),Z5697,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6915,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z559,(R Z4432 u90 90),Z7618,Z559⟩,⟨(R Z1279 u29 29),(R Z5209 u90 90),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R Z2204 u110 110),Z6094,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3237,Z7040,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R Z7251 u92 92),(R u65 Z32 65)⟩,⟨Z900,Z4798,Z900,Z900⟩,⟨(R u93 Z1506 93),Z5407,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2490 49),Z6476,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z192,Z3854,(R Z7365 u16 16),Z192⟩,⟨Z1038,Z4940,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5546 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2664,Z6800,Z2664,Z2664⟩⟩,⟨⟨Z388,Z4194,Z7479,Z388⟩,⟨Z1160,(R Z5093 u78 78),Z1160,Z1160⟩,⟨Z2021,Z5780,Z2021,Z2021⟩,⟨(R Z2968 u62 62),Z6937,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z612 u92 92),Z4566,Z7652,(R Z612 u92 92)⟩,⟨Z1320,(R Z5234 u87 87),Z1320,Z1320⟩,⟨(R u107 Z2232 107),Z6200,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7095,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7288,(R u65 Z65 65)⟩,⟨Z944,(R Z4823 u87 87),Z944,Z944⟩,⟨(R Z1545 u62 62),(R Z5436 u90 90),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u113 Z2517 113),(R Z6562 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z255,(R Z3980 u78 78),Z7399,Z255⟩,⟨Z1098,(R Z4976 u87 87),Z1098,Z1098⟩,⟨(R u107 Z1827 107),(R Z5593 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z6839 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R Z7527 u92 92),(R u1 Z414 1)⟩,⟨Z1206,(R (R Z5122 u78 78) u90 90),Z1206,Z1206⟩,⟨Z2058,Z5867,Z2058,Z2058⟩,⟨(R u107 Z3033 107),Z6966,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4672,(R Z7695 u92 92),(R Z693 u16 16)⟩,⟨Z1371,Z5272,Z1371,Z1371⟩,⟨(R u43 Z2248 43),Z6296,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3394,Z7149,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R Z7315 u16 16),(R u65 Z126 65)⟩,⟨Z990,Z4861,Z990,Z990⟩,⟨(R u93 Z1599 93),Z5470,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2549 113),Z6718,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z330,(R Z4050 u78 78),Z7423,Z330⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨Z1873,(R Z5637 u90 90),Z1873,Z1873⟩,⟨Z2807,Z6886,Z2807,Z2807⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4358,(R Z7578 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1238,(R Z5159 u78 78),Z1238,Z1238⟩,⟨(R Z2100 u120 120),Z6042,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z3099 u128 128),(R Z6992 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z767,Z4745,(R Z7760 u92 92),Z767⟩,⟨Z1415,Z5311,Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z6340,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,Z7190,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7232,(R u65 Z20 65)⟩,⟨Z828,Z4774,Z828,Z828⟩,⟨Z1435,Z5353,Z1435,Z1435⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6434,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z177,Z3813,(R Z7348 u16 16),Z177⟩,⟨Z1016,(R Z4914 u78 78),Z1016,Z1016⟩,⟨(R u64 Z1643 64),(R (R Z5514 u87 87) u90 90),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2614 113),(R Z6770 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,(R Z4142 u78 78),(R Z7451 u92 92),Z372⟩,⟨Z1144,(R Z5072 u78 78),Z1144,Z1144⟩,⟨(R u102 Z1981 102),Z5754,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6920 u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4458 u90 90),Z7634,(R Z586 u16 16)⟩,⟨Z1308,Z5215,Z1308,Z1308⟩,⟨(R u43 Z2212 43),(R Z6132 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7053 u16 16),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z7257,(R u1 Z37 1)⟩,⟨Z906,Z4803,Z906,Z906⟩,⟨(R (R u93 Z1516 93) u125 125),(R (R Z5418 u87 87) u90 90),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u49 Z2505 49),(R Z6494 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R Z7377 u16 16),(R u1 Z206 1)⟩,⟨Z1042,(R Z4953 u90 90),Z1042,Z1042⟩,⟨(R Z1754 u38 38),(R Z5566 u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2675 u120 120),Z6809,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z393,Z4206,Z7489,Z393⟩,⟨Z1164,(R Z5099 u78 78),Z1164,Z1164⟩,⟨Z2035,Z5802,Z2035,Z2035⟩,⟨Z2975,Z6941,Z2975,Z2975⟩⟩,⟨⟨(R Z617 u92 92),Z4571,Z7656,(R Z617 u92 92)⟩,⟨Z1324,(R Z5242 u90 90),Z1324,Z1324⟩,⟨(R u107 Z2236 107),(R Z6234 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3322,Z7113,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R Z7296 u16 16),(R u65 Z69 65)⟩,⟨Z958,(R Z4829 u90 90),Z958,Z958⟩,⟨Z1572,(R Z5442 u90 90),Z1572,Z1572⟩,⟨(R u113 Z2521 113),Z6582,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3984,Z7407,(R Z272 u38 38)⟩,⟨Z1102,(R Z4982 u90 90),Z1102,Z1102⟩,⟨Z1837,(R Z5610 u90 90),Z1837,Z1837⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4274,Z7534,(R u65 Z446 65)⟩,⟨(R u56 Z1210 56),(R Z5131 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2068 56),Z5972,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3042 107),Z6971,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z697 u16 16),Z4690,Z7723,(R Z697 u16 16)⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨(R u43 Z2252 43),Z6304,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3433,(R Z7175 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R Z7322 u16 16) u92 92),Z139⟩,⟨Z994,Z4867,Z994,Z994⟩,⟨Z1605,Z5476,Z1605,Z1605⟩,⟨(R u113 Z2553 113),Z6725,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4064,Z7428,(R Z347 u87 87)⟩,⟨Z1124,Z5036,Z1124,Z1124⟩,⟨Z1884,(R Z5644 u90 90),Z1884,Z1884⟩,⟨(R (R Z2835 u87 87) u120 120),Z6897,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4370 u87 87) u90 90),(R Z7588 u92 92),(R u43 Z522 43)⟩,⟨(R Z1248 u87 87),(R Z5172 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6054,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7002,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z775,(R Z4752 u78 78),Z7772,Z775⟩,⟨Z1419,Z5317,Z1419,Z1419⟩,⟨(R u45 Z2310 45),Z6354,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3488,Z7196,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z7236,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4783,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),Z5377,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u64 Z2452 64),Z6450,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z184,Z3827,(R (R Z7354 u16 16) u92 92),Z184⟩,⟨Z1022,(R Z4920 u78 78),Z1022,Z1022⟩,⟨Z1659,(R (R Z5520 u87 87) u90 90),Z1659,Z1659⟩,⟨Z2628,(R Z6775 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z380,(R Z4164 u78 78),Z7456,Z380⟩,⟨Z1149,(R Z5079 u78 78),Z1149,Z1149⟩,⟨(R (R u102 Z1990 102) u110 110),Z5760,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u56 Z2863 56),(R Z6926 u16 16),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4476,Z7641,(R Z590 u16 16)⟩,⟨Z1312,Z5221,Z1312,Z1312⟩,⟨(R u43 Z2223 43),(R Z6170 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3270 64),(R Z7063 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7266,(R u1 Z41 1)⟩,⟨Z925,Z4808,Z925,Z925⟩,⟨Z1530,(R Z5424 u87 87),Z1530,Z1530⟩,⟨(R u113 Z2509 113),Z6520,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7381 u16 16),(R u65 Z227 65)⟩,⟨(R Z1067 u29 29),Z4959,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1770 102),(R Z5572 u87 87),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2679 u120 120),(R Z6819 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z397,Z4220,Z7504,Z397⟩,⟨Z1168,(R (R Z5108 u78 78) u87 87),Z1168,Z1168⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R u126 Z2989 126),Z6950,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4586,Z7667,(R u45 Z627 45)⟩,⟨Z1330,Z5251,Z1330,Z1330⟩,⟨(R u107 Z2240 107),(R Z6246 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3339,(R Z7128 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R Z7301 u16 16),(R u1 Z89 1)⟩,⟨Z971,(R Z4835 u90 90),Z971,Z971⟩,⟨Z1580,Z5448,Z1580,Z1580⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3998 u90 90),(R Z7413 u92 92),(R u102 Z289 102)⟩,⟨Z1106,(R Z4990 u90 90),Z1106,Z1106⟩,⟨Z1849,(R Z5616 u90 90),Z1849,Z1849⟩,⟨(R u102 Z2770 102),Z6853,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z475,(R Z4316 u87 87),(R Z7568 u92 92),Z475⟩,⟨Z1215,(R Z5137 u78 78),Z1215,Z1215⟩,⟨(R u102 Z2079 102),Z5994,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z3056,Z6975,Z3056,Z3056⟩⟩,⟨⟨(R Z748 u16 16),Z4708,Z7728,(R Z748 u16 16)⟩,⟨Z1401,Z5293,Z1401,Z1401⟩,⟨(R u107 Z2272 107),(R Z6312 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3439,(R Z7179 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z160,Z3758,(R Z7327 u16 16),Z160⟩,⟨Z998,Z4889,Z998,Z998⟩,⟨(R u93 Z1614 93),Z5489,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2557 113),Z6739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4088,Z7432,(R Z351 u87 87)⟩,⟨Z1128,Z5050,Z1128,Z1128⟩,⟨Z1888,Z5665,Z1888,Z1888⟩,⟨(R Z2839 u87 87),Z6904,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4396 u87 87),Z7598,(R u107 Z545 107)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5178 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),Z7006,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z810,(R Z4756 u78 78),Z7782,Z810⟩,⟨Z1423,Z5324,Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z6368,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,Z7207,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7244,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4790,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5387,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2483 u110 110),Z6460,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z188,Z3842,(R (R Z7358 u16 16) u92 92),Z188⟩,⟨Z1031,Z4932,Z1031,Z1031⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5531 u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2648,Z6784,Z2648,Z2648⟩⟩,⟨⟨Z384,(R Z4178 u78 78),Z7464,Z384⟩,⟨Z1154,(R (R Z5088 u78 78) u87 87),Z1154,Z1154⟩,⟨(R (R u102 Z1995 102) u110 110),Z5773,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u113 Z2934 113),Z6933,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z596,Z4512,(R Z7647 u92 92),Z596⟩,⟨Z1316,(R Z5226 u87 87),Z1316,Z1316⟩,⟨(R u107 Z2227 107),Z6186,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3274 64),Z7078,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7281,(R u1 Z45 1)⟩,⟨(R Z933 u90 90),(R Z4814 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1540 u29 29),(R Z5430 u87 87),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u113 Z2513 113),(R Z6536 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R Z7389 u16 16),(R u65 Z237 65)⟩,⟨(R Z1091 u87 87),Z4965,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5580 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z6823,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z402,Z4233,(R Z7522 u92 92),Z402⟩,⟨Z1201,(R (R Z5114 u78 78) u87 87),Z1201,Z1201⟩,⟨Z2054,Z5851,Z2054,Z2054⟩,⟨(R u43 Z3009 43),Z6962,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4620,(R Z7688 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R Z6266 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3372,Z7139,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7307 u16 16),(R u65 Z116 65)⟩,⟨(R Z985 u87 87),Z4844,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1590,Z5464,Z1590,Z1590⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z4026,Z7418,Z309⟩,⟨Z1110,Z4999,Z1110,Z1110⟩,⟨Z1858,(R Z5624 u90 90),Z1858,Z1858⟩,⟨Z2787,Z6870,Z2787,Z2787⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4346,Z7572,(R (R Z506 u78 78) u90 90)⟩,⟨(R u56 Z1219 56),(R Z5152 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u102 Z2086 102),Z6014,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u64 Z3070 64),(R Z6982 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z753,Z4736,(R Z7738 u92 92),Z753⟩,⟨(R Z1409 u92 92),Z5300,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2276 107),Z6328,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3455,(R Z7184 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z164,Z3763,(R (R Z7333 u16 16) u92 92),Z164⟩,⟨Z1002,Z4897,Z1002,Z1002⟩,⟨Z1626,Z5496,Z1626,Z1626⟩,⟨(R u49 Z2588 49),Z6753,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z356,Z4104,Z7440,Z356⟩,⟨Z1134,(R (R Z5060 u78 78) u90 90),Z1134,Z1134⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5671,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6908,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4412 u87 87),Z7602,(R u107 Z554 107)⟩,⟨Z1258,(R Z5186 u78 78),Z1258,Z1258⟩,⟨Z2195,Z6078,Z2195,Z2195⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7017,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z820,(R Z4762 u78 78),Z820,Z820⟩,⟨Z1427,(R Z5335 u87 87),Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z6406,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3505,Z7218,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7227,(R u1 Z9 1)⟩,⟨(R Z825 u78 78),(R Z4770 u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1432,(R Z5347 u90 90),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6422,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z173,Z3799,(R (R Z7343 u16 16) u92 92),Z173⟩,⟨Z1007,(R (R Z4908 u78 78) u90 90),Z1007,Z1007⟩,⟨Z1636,(R (R Z5509 u87 87) u90 90),Z1636,Z1636⟩,⟨(R u113 Z2605 113),(R Z6764 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,(R Z4132 u78 78),(R Z7448 u92 92),Z365⟩,⟨Z1140,(R Z5067 u78 78),Z1140,Z1140⟩,⟨(R u102 Z1975 102),Z5699,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2852 56),(R Z6917 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z565,(R Z4444 u90 90),Z7619,Z565⟩,⟨(R u93 Z1292 93),Z5210,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z6112,Z2205,Z2205⟩,⟨Z3255,Z7044,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7252 u92 92),(R u65 Z34 65)⟩,⟨Z901,(R Z4799 u87 87),Z901,Z901⟩,⟨(R u93 Z1509 93),Z5409,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2495 49),Z6480,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z193,Z3858,(R Z7366 u16 16),Z193⟩,⟨(R Z1039 u92 92),Z4942,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5548 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,Z6802,Z2669,Z2669⟩⟩,⟨⟨Z389,Z4196,Z7481,Z389⟩,⟨Z1161,(R Z5095 u78 78),Z1161,Z1161⟩,⟨Z2022,Z5782,Z2022,Z2022⟩,⟨Z2970,Z6938,Z2970,Z2970⟩⟩,⟨⟨(R Z614 u92 92),Z4568,Z7653,(R Z614 u92 92)⟩,⟨Z1321,(R Z5237 u90 90),Z1321,Z1321⟩,⟨(R u107 Z2233 107),Z6202,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R Z7293 u16 16),(R u65 Z66 65)⟩,⟨Z953,(R Z4825 u87 87),Z953,Z953⟩,⟨(R u93 Z1547 93),(R Z5437 u90 90),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2518 113),(R Z6564 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z258,Z3981,(R Z7401 u92 92),Z258⟩,⟨Z1099,(R Z4978 u87 87),Z1099,Z1099⟩,⟨(R u107 Z1828 107),(R Z5595 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),(R Z6842 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R Z7528 u92 92),(R u65 Z434 65)⟩,⟨Z1207,(R (R Z5124 u78 78) u90 90),Z1207,Z1207⟩,⟨(R u56 Z2059 56),Z5954,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3035 107),Z6967,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4674,Z7702,(R Z694 u16 16)⟩,⟨Z1373,Z5274,Z1373,Z1373⟩,⟨(R u43 Z2249 43),Z6298,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3395,Z7160,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R Z7316 u16 16),(R u65 Z127 65)⟩,⟨Z991,Z4862,Z991,Z991⟩,⟨(R u93 Z1601 93),Z5472,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2550 113),Z6719,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z331,(R Z4052 u78 78),(R Z7424 u92 92),Z331⟩,⟨Z1115,Z5018,Z1115,Z1115⟩,⟨Z1876,(R Z5638 u90 90),Z1876,Z1876⟩,⟨Z2827,Z6888,Z2827,Z2827⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4360,Z7579,(R (R Z511 u78 78) u90 90)⟩,⟨Z1239,(R Z5160 u78 78),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6044,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6997 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z772,Z4748,(R Z7763 u92 92),Z772⟩,⟨Z1416,(R Z5313 u87 87),Z1416,Z1416⟩,⟨(R u45 Z2301 45),Z6342,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,Z7191,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z7233,(R u65 Z21 65)⟩,⟨(R Z829 u78 78),Z4778,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1437,Z5360,Z1437,Z1437⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6436,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z178,Z3816,(R Z7349 u16 16),Z178⟩,⟨Z1018,(R Z4915 u78 78),Z1018,Z1018⟩,⟨(R Z1646 u16 16),(R (R Z5515 u87 87) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2616 113),(R Z6772 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4150 u78 78),Z7453,(R Z377 u16 16)⟩,⟨Z1145,(R Z5073 u78 78),Z1145,Z1145⟩,⟨(R u102 Z1982 102),Z5755,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z6922 u16 16) u92 92),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4466 u90 90),Z7638,(R Z587 u16 16)⟩,⟨Z1309,Z5216,Z1309,Z1309⟩,⟨(R u43 Z2213 43),Z6134,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3262 u128 128),(R Z7055 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,Z7259,(R u1 Z38 1)⟩,⟨Z907,Z4804,Z907,Z907⟩,⟨(R (R u93 Z1517 93) u125 125),(R Z5419 u87 87),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u113 Z2506 113),(R Z6496 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R Z7378 u16 16),(R u65 Z221 65)⟩,⟨(R Z1063 u29 29),Z4954,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1755,(R Z5567 u87 87),Z1755,Z1755⟩,⟨(R Z2676 u120 120),Z6811,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z394,Z4208,Z7492,Z394⟩,⟨Z1165,(R Z5101 u78 78),Z1165,Z1165⟩,⟨Z2038,Z5804,Z2038,Z2038⟩,⟨(R u126 Z2978 126),Z6942,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z618,Z4572,Z7657,Z618⟩,⟨Z1325,(R Z5244 u90 90),Z1325,Z1325⟩,⟨(R u107 Z2237 107),(R Z6236 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3324,Z7114,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R (R Z7297 u16 16) u92 92),(R u65 Z70 65)⟩,⟨Z959,(R Z4831 u90 90),Z959,Z959⟩,⟨Z1577,Z5444,Z1577,Z1577⟩,⟨Z2522,Z6584,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z277 102),Z3990,Z7408,(R u102 Z277 102)⟩,⟨Z1103,(R Z4985 u90 90),Z1103,Z1103⟩,⟨Z1840,(R Z5611 u90 90),Z1840,Z1840⟩,⟨(R (R Z2759 u38 38) u62 62),Z6850,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z459,Z4294,Z7536,Z459⟩,⟨(R u56 Z1211 56),(R Z5132 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2069 56),Z5978,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u107 Z3044 107),(R Z6972 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z724,Z4692,Z7724,Z724⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6306,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3434,(R Z7176 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7323 u16 16),Z141⟩,⟨Z995,Z4870,Z995,Z995⟩,⟨Z1608,Z5478,Z1608,Z1608⟩,⟨(R u113 Z2554 113),Z6726,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z348,Z4076,Z7429,Z348⟩,⟨Z1125,Z5042,Z1125,Z1125⟩,⟨Z1885,(R Z5646 u90 90),Z1885,Z1885⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6901 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4372 u87 87) u90 90),(R Z7593 u92 92),(R u43 Z531 43)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5173 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6056,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7003,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z776,(R Z4753 u78 78),Z7773,Z776⟩,⟨Z1420,Z5318,Z1420,Z1420⟩,⟨(R u45 Z2311 45),Z6356,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3489,Z7198,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7238 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4784,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),Z5379,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),(R Z6454 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z185,Z3828,(R (R Z7355 u16 16) u92 92),Z185⟩,⟨Z1025,Z4922,Z1025,Z1025⟩,⟨Z1665,(R Z5526 u87 87),Z1665,Z1665⟩,⟨(R u56 Z2645 56),(R Z6776 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z381,(R Z4168 u78 78),Z7457,Z381⟩,⟨Z1150,(R Z5083 u78 78),Z1150,Z1150⟩,⟨(R (R u102 Z1991 102) u110 110),Z5768,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u49 Z2902 49),(R Z6927 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4488,(R Z7643 u92 92),(R Z591 u16 16)⟩,⟨Z1313,(R (R Z5222 u87 87) u90 90),Z1313,Z1313⟩,⟨(R u43 Z2224 43),Z6174,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3271 64),(R Z7065 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7275,(R u1 Z42 1)⟩,⟨(R Z930 u90 90),Z4810,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1531,(R Z5425 u87 87),Z1531,Z1531⟩,⟨(R u113 Z2510 113),Z6526,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3875,(R Z7383 u16 16),(R u65 Z231 65)⟩,⟨(R Z1068 u29 29),Z4960,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u102 Z1774 102),(R Z5574 u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2680 u120 120),Z6820,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z398,Z4228,Z7507,Z398⟩,⟨Z1171,(R (R Z5109 u78 78) u87 87),Z1171,Z1171⟩,⟨Z2046,Z5840,Z2046,Z2046⟩,⟨(R Z2996 u90 90),Z6959,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4588,Z7668,(R u109 Z657 109)⟩,⟨Z1331,Z5252,Z1331,Z1331⟩,⟨(R u107 Z2241 107),(R Z6250 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(R Z7131 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7302 u16 16),(R u1 Z91 1)⟩,⟨Z982,(R Z4837 u90 90),Z982,Z982⟩,⟨Z1581,Z5449,Z1581,Z1581⟩,⟨(R u49 Z2526 49),Z6594,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4000 u90 90),Z7414,(R Z294 u78 78)⟩,⟨Z1107,Z4992,Z1107,Z1107⟩,⟨Z1850,(R Z5618 u90 90),Z1850,Z1850⟩,⟨(R u126 (R u102 Z2777 102) 126),Z6857,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z478,Z4330,Z7569,Z478⟩,⟨(R u56 Z1216 56),(R Z5148 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2080,Z5996,Z2080,Z2080⟩,⟨(R u64 Z3063 64),Z6977,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4728,(R Z7735 u92 92),(R Z749 u16 16)⟩,⟨Z1403,Z5295,Z1403,Z1403⟩,⟨(R u107 Z2273 107),Z6314,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3451,(R Z7181 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3759,(R Z7328 u16 16),Z161⟩,⟨Z999,Z4891,Z999,Z999⟩,⟨Z1617,Z5491,Z1617,Z1617⟩,⟨(R u113 Z2558 113),Z6742,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4096,(R Z7434 u92 92),(R Z352 u87 87)⟩,⟨Z1131,Z5055,Z1131,Z1131⟩,⟨Z1889,Z5666,Z1889,Z1889⟩,⟨(R u56 Z2841 56),Z6905,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4400 u87 87),Z7599,(R u107 Z547 107)⟩,⟨(R Z1253 u120 120),(R Z5180 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2178,Z6068,Z2178,Z2178⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z7007,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z811,(R Z4758 u78 78),Z7784,Z811⟩,⟨Z1424,Z5326,Z1424,Z1424⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3496,Z7215,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z7246,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4793,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1500 93),Z5402,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6462,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z189,Z3843,(R (R Z7360 u16 16) u92 92),Z189⟩,⟨Z1034,Z4934,Z1034,Z1034⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5542 u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2652,Z6786,Z2652,Z2652⟩⟩,⟨⟨Z385,(R Z4180 u78 78),Z7475,Z385⟩,⟨Z1155,(R (R Z5089 u78 78) u90 90),Z1155,Z1155⟩,⟨Z2017,Z5774,Z2017,Z2017⟩,⟨(R Z2942 u125 125),Z6934,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z602,Z4554,(R Z7648 u92 92),Z602⟩,⟨Z1317,(R Z5229 u87 87),Z1317,Z1317⟩,⟨(R u107 Z2228 107),(R Z6194 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7083,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7283,(R u65 Z62 65)⟩,⟨(R Z934 u90 90),(R Z4816 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1541 u29 29) u62 62),(R Z5431 u90 90),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u113 Z2514 113),(R Z6552 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R Z7390 u16 16),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z4966 u87 87) u90 90),Z1095,Z1095⟩,⟨(R u107 Z1815 107),(R Z5585 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),Z6824,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z404,Z4234,(R Z7523 u92 92),Z404⟩,⟨Z1203,(R (R Z5115 u78 78) u90 90),Z1203,Z1203⟩,⟨(R u56 Z2055 56),Z5854,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u43 Z3018 43),Z6963,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4652,(R Z7692 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1362,Z5268,Z1362,Z1362⟩,⟨(R u43 Z2245 43),(R Z6276 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3378,Z7140,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R Z7308 u16 16),(R u65 Z117 65)⟩,⟨Z986,Z4846,Z986,Z986⟩,⟨Z1591,Z5466,Z1591,Z1591⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z310,Z4028,Z7419,Z310⟩,⟨Z1111,Z5012,Z1111,Z1111⟩,⟨Z1859,(R Z5632 u90 90),Z1859,Z1859⟩,⟨(R u56 Z2795 56),Z6871,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4348,Z7573,(R Z507 u78 78)⟩,⟨(R u56 Z1220 56),(R Z5154 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u102 Z2088 102),Z6034,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z3076,Z6983,Z3076,Z3076⟩⟩,⟨⟨Z756,(R Z4738 u90 90),(R Z7739 u92 92),Z756⟩,⟨(R Z1410 u92 92),Z5302,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2277 107),Z6332,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3458,(R Z7185 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z165,Z3764,(R Z7334 u16 16),Z165⟩,⟨Z1003,Z4902,Z1003,Z1003⟩,⟨(R u64 Z1629 64),Z5498,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2591 49),(R Z6754 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z357,Z4112,Z7441,Z357⟩,⟨Z1135,(R Z5061 u78 78),Z1135,Z1135⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5692,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2847 56),Z6909,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4418 u87 87),Z7608,(R u107 Z556 107)⟩,⟨(R Z1275 u29 29),(R Z5191 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2201,Z6080,Z2201,Z2201⟩,⟨Z3211,Z7022,Z3211,Z3211⟩⟩,⟨⟨Z821,(R Z4763 u78 78),Z821,Z821⟩,⟨Z1428,(R Z5337 u87 87),Z1428,Z1428⟩,⟨(R u45 Z2333 45),(R Z6410 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3517,Z7221,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7228 u92 92),(R u1 Z18 1)⟩,⟨(R Z826 u78 78),(R Z4771 u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1433,(R Z5349 u90 90),Z1433,Z1433⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6426,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z175,Z3800,(R Z7344 u16 16),Z175⟩,⟨Z1008,(R Z4909 u78 78),Z1008,Z1008⟩,⟨(R u64 Z1638 64),(R (R Z5511 u87 87) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2612 113),(R Z6766 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,(R (R Z4136 u78 78) u87 87),(R Z7449 u92 92),Z366⟩,⟨Z1142,(R Z5068 u78 78),Z1142,Z1142⟩,⟨(R u102 Z1976 102),Z5701,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2853 56),(R Z6918 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z573,(R Z4450 u90 90),Z7628,Z573⟩,⟨(R u93 Z1293 93),Z5212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2206 u110 110),Z6118,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7045,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3598,(R Z7253 u92 92),Z35⟩,⟨Z904,(R Z4800 u90 90),Z904,Z904⟩,⟨(R (R u93 Z1514 93) u125 125),Z5411,(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u49 Z2496 49),Z6482,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3859,(R Z7367 u16 16),Z194⟩,⟨(R Z1040 u92 92),Z4946,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1731,(R Z5550 u87 87),Z1731,Z1731⟩,⟨Z2670,Z6803,Z2670,Z2670⟩⟩,⟨⟨Z390,(R Z4202 u90 90),Z7483,Z390⟩,⟨Z1162,(R Z5096 u78 78),Z1162,Z1162⟩,⟨Z2025,Z5787,Z2025,Z2025⟩,⟨(R Z2972 u62 62),Z6939,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z615 u92 92),Z4569,Z7654,(R Z615 u92 92)⟩,⟨Z1322,(R Z5240 u90 90),Z1322,Z1322⟩,⟨(R u107 Z2234 107),Z6218,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R Z7108 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7294 u16 16),(R u65 Z67 65)⟩,⟨Z954,(R Z4826 u90 90),Z954,Z954⟩,⟨(R u126 (R u93 Z1549 93) 126),(R Z5438 u90 90),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨(R u113 Z2519 113),Z6570,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3982,Z7402,Z261⟩,⟨Z1100,(R Z4979 u90 90),Z1100,Z1100⟩,⟨(R u107 Z1830 107),(R Z5597 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2726 113),(R Z6844 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4254,Z7531,(R u65 Z437 65)⟩,⟨(R u56 Z1208 56),(R (R Z5126 u78 78) u90 90),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2066 56),Z5960,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u107 Z3037 107),Z6968,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4676,Z7703,(R Z695 u16 16)⟩,⟨Z1381,Z5276,Z1381,Z1381⟩,⟨(R u43 Z2250 43),Z6300,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3399,(R Z7173 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R Z7320 u16 16),(R u65 Z128 65)⟩,⟨Z992,Z4863,Z992,Z992⟩,⟨(R u93 Z1602 93),Z5474,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2551 113),Z6722,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z333,Z4056,Z7425,Z333⟩,⟨Z1121,Z5020,Z1121,Z1121⟩,⟨Z1879,(R Z5640 u90 90),Z1879,Z1879⟩,⟨Z2830,Z6889,Z2830,Z2830⟩⟩,⟨⟨Z512,Z4366,Z7584,Z512⟩,⟨Z1241,(R Z5162 u78 78),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6050,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6999 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z773,Z4750,(R Z7764 u92 92),Z773⟩,⟨Z1417,(R Z5314 u90 90),Z1417,Z1417⟩,⟨(R u45 Z2306 45),Z6344,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,(R Z7192 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7234,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1438,Z5373,Z1438,Z1438⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6438,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z179,Z3823,(R Z7351 u16 16),Z179⟩,⟨Z1019,(R Z4916 u78 78),Z1019,Z1019⟩,⟨Z1653,(R (R Z5516 u87 87) u90 90),Z1653,Z1653⟩,⟨(R u113 Z2617 113),(R Z6773 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4152 u78 78),Z7454,(R Z378 u16 16)⟩,⟨Z1146,(R (R Z5075 u78 78) u90 90),Z1146,Z1146⟩,⟨(R u102 Z1985 102),Z5756,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6923 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4468 u90 90),Z7639,(R Z588 u16 16)⟩,⟨Z1310,Z5217,Z1310,Z1310⟩,⟨(R u43 Z2214 43),Z6136,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3263 u125 125),(R (R Z7058 u16 16) u92 92),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7262,(R u1 Z39 1)⟩,⟨Z921,Z4806,Z921,Z921⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z5421 u87 87),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u113 Z2507 113),Z6498,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R Z7379 u16 16),(R u65 Z225 65)⟩,⟨(R Z1064 u29 29),Z4956,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R Z1756 u38 38),(R Z5569 u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2677 u120 120),Z6812,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z395,Z4214,(R Z7502 u92 92),Z395⟩,⟨Z1166,(R (R (R Z5102 u78 78) u87 87) u90 90),Z1166,Z1166⟩,⟨Z2041,Z5806,Z2041,Z2041⟩,⟨(R u126 Z2983 126),Z6943,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4578,Z7663,(R u45 Z622 45)⟩,⟨Z1326,(R Z5246 u90 90),Z1326,Z1326⟩,⟨(R u107 Z2238 107),(R Z6242 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3325,Z7115,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7298 u16 16),(R u65 Z71 65)⟩,⟨Z960,(R Z4832 u90 90),Z960,Z960⟩,⟨Z1578,Z5445,Z1578,Z1578⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3992,Z7411,(R u102 Z283 102)⟩,⟨Z1104,(R Z4986 u90 90),Z1104,Z1104⟩,⟨Z1841,(R Z5612 u90 90),Z1841,Z1841⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6851,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z471,Z4304,Z7554,Z471⟩,⟨Z1213,(R Z5133 u78 78),Z1213,Z1213⟩,⟨(R u102 Z2076 102),Z5984,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u107 Z3045 107),Z6973,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4700,Z7725,(R Z746 u16 16)⟩,⟨Z1397,Z5284,Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z6308,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3436,(R Z7177 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z158,Z3724,(R Z7325 u16 16),Z158⟩,⟨Z996,Z4873,Z996,Z996⟩,⟨(R u93 Z1610 93),Z5480,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2555 113),Z6727,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4082,Z7430,(R Z349 u87 87)⟩,⟨Z1126,Z5044,Z1126,Z1126⟩,⟨Z1886,(R Z5651 u90 90),Z1886,Z1886⟩,⟨(R (R Z2837 u87 87) u120 120),Z6902,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4374 u87 87),(R Z7595 u92 92),(R u43 Z532 43)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5175 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2155,(R Z6062 u92 92),Z2155,Z2155⟩,⟨(R u45 Z3119 45),Z7004,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z808,(R (R Z4754 u78 78) u87 87),Z7776,Z808⟩,⟨Z1421,Z5321,Z1421,Z1421⟩,⟨(R u109 Z2319 109),(R Z6364 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3491,Z7199,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,Z7239,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4786 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5381,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2479,(R Z6456 u92 92),Z2479,Z2479⟩⟩,⟨⟨Z186,Z3829,(R (R Z7356 u16 16) u92 92),Z186⟩,⟨Z1027,Z4927,Z1027,Z1027⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5527 u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u56 Z2646 56),Z6780,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z382,(R Z4170 u78 78),Z7458,Z382⟩,⟨Z1151,(R Z5085 u78 78),Z1151,Z1151⟩,⟨(R (R u102 Z1993 102) u110 110),Z5769,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u113 Z2921 113),(R Z6928 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z592,Z4496,(R Z7644 u92 92),Z592⟩,⟨Z1314,(R Z5223 u87 87),Z1314,Z1314⟩,⟨(R u43 Z2225 43),Z6176,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7071,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7278,(R u1 Z43 1)⟩,⟨(R Z931 u90 90),Z4812,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1533,(R Z5426 u87 87),Z1533,Z1533⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7386 u16 16),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4961,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1781,(R Z5576 u87 87),Z1781,Z1781⟩,⟨Z2681,Z6821,Z2681,Z2681⟩⟩,⟨⟨Z399,Z4230,Z7509,Z399⟩,⟨Z1172,(R (R Z5110 u78 78) u87 87),Z1172,Z1172⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨Z2999,Z6960,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z659 109),Z4600,Z7673,(R u109 Z659 109)⟩,⟨Z1332,Z5253,Z1332,Z1332⟩,⟨Z2242,(R (R Z6254 u16 16) u92 92),Z2242,Z2242⟩,⟨Z3357,(R Z7134 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R Z7303 u16 16),(R u1 Z100 1)⟩,⟨(R Z983 u87 87),Z4839,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1582,Z5451,Z1582,Z1582⟩,⟨(R u49 Z2527 49),Z6638,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z4010,Z7415,Z300⟩,⟨Z1108,Z4993,Z1108,Z1108⟩,⟨Z1853,(R Z5620 u90 90),Z1853,Z1853⟩,⟨(R u126 Z2778 126),Z6863,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z489,Z4332,Z7570,Z489⟩,⟨(R u56 Z1217 56),(R Z5150 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2082,Z6006,Z2082,Z2082⟩,⟨(R u64 Z3065 64),Z6978,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z750,(R Z4733 u78 78),(R Z7736 u92 92),Z750⟩,⟨(R Z1407 u92 92),Z5297,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2274 107),Z6316,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3452,(R Z7182 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3760,(R Z7329 u16 16),Z162⟩,⟨Z1000,Z4893,Z1000,Z1000⟩,⟨(R Z1623 u87 87),Z5493,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2575,Z6745,Z2575,Z2575⟩⟩,⟨⟨Z353,Z4098,Z7435,Z353⟩,⟨Z1132,(R Z5058 u78 78),Z1132,Z1132⟩,⟨Z1890,Z5667,Z1890,Z1890⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6906,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4402 u87 87),Z7600,(R u107 Z548 107)⟩,⟨Z1254,(R Z5182 u78 78),Z1254,Z1254⟩,⟨Z2179,Z6070,Z2179,Z2179⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),Z7012,(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z812,(R Z4759 u78 78),Z7788,Z812⟩,⟨Z1425,(R Z5330 u87 87),Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6402,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,Z7216,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7248 u92 92),(R u65 Z30 65)⟩,⟨Z883,Z4794,Z883,Z883⟩,⟨(R u93 Z1503 93),Z5403,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6466,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z190,Z3845,(R Z7363 u16 16),Z190⟩,⟨(R Z1036 u92 92),Z4937,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5544 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2662,Z6789,Z2662,Z2662⟩⟩,⟨⟨Z386,(R Z4186 u78 78),Z7476,Z386⟩,⟨Z1158,(R Z5090 u78 78),Z1158,Z1158⟩,⟨Z2018,Z5776,Z2018,Z2018⟩,⟨Z2946,Z6935,Z2946,Z2946⟩⟩,⟨⟨Z606,Z4556,(R Z7649 u92 92),Z606⟩,⟨Z1318,(R Z5230 u87 87),Z1318,Z1318⟩,⟨(R u107 Z2229 107),(R Z6196 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7086,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7284,(R u65 Z63 65)⟩,⟨Z936,(R Z4820 u87 87),Z936,Z936⟩,⟨(R (R Z1542 u29 29) u62 62),(R Z5433 u90 90),(R (R Z1542 u29 29) u62 62),(R (R Z1542 u29 29) u62 62)⟩,⟨(R u113 Z2515 113),(R Z6554 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3976,(R Z7393 u16 16),Z247⟩,⟨Z1096,(R Z4969 u87 87),Z1096,Z1096⟩,⟨(R u107 Z1818 107),(R Z5588 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),Z6830,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z405,Z4235,(R Z7525 u92 92),Z405⟩,⟨Z1204,(R (R Z5117 u78 78) u90 90),Z1204,Z1204⟩,⟨Z2056,Z5856,Z2056,Z2056⟩,⟨(R u107 Z3028 107),Z6964,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z688,Z4656,(R Z7693 u92 92),Z688⟩,⟨Z1365,Z5270,Z1365,Z1365⟩,⟨(R u43 Z2246 43),(R Z6278 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3392,Z7141,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R (R Z7310 u16 16) u92 92),(R u65 Z118 65)⟩,⟨(R Z988 u87 87),Z4848,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨(R u49 Z2531 49),(R Z6715 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,Z4040,Z7420,Z320⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨Z1862,(R Z5633 u90 90),Z1862,Z1862⟩,⟨(R u56 Z2796 56),Z6872,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4350,Z7574,(R (R Z508 u78 78) u90 90)⟩,⟨(R u56 Z1221 56),(R Z5156 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u102 Z2090 102),Z6036,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3080,Z6988,Z3080,Z3080⟩⟩,⟨⟨Z758,Z4741,(R Z7754 u92 92),Z758⟩,⟨(R Z1411 u92 92),Z5304,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2278 107),Z6336,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3460,(R Z7186 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z166,Z3773,(R Z7336 u16 16),Z166⟩,⟨Z1004,(R Z4904 u78 78),Z1004,Z1004⟩,⟨Z1630,Z5500,Z1630,Z1630⟩,⟨(R u113 Z2602 113),Z6755,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z359,Z4120,Z7442,Z359⟩,⟨Z1137,(R Z5063 u78 78),Z1137,Z1137⟩,⟨(R u109 Z1931 109),Z5693,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6911,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4422 u90 90),Z7612,(R u107 Z557 107)⟩,⟨(R Z1276 u29 29),Z5193,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R Z2202 u110 110),Z6088,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u64 Z3218 64),Z7023,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z822,(R Z4765 u78 78),Z822,Z822⟩,⟨Z1429,(R Z5339 u87 87),Z1429,Z1429⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3545,Z7229,(R u65 Z19 65)⟩,⟨(R Z827 u78 78),Z4772,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1434,(R Z5351 u90 90),Z1434,Z1434⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6430,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z176,Z3810,(R Z7347 u16 16),Z176⟩,⟨Z1009,(R Z4911 u78 78),Z1009,Z1009⟩,⟨(R u64 Z1640 64),(R (R Z5512 u87 87) u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2613 113),(R Z6767 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z369,(R (R Z4138 u78 78) u90 90),(R Z7450 u92 92),Z369⟩,⟨Z1143,(R Z5070 u78 78),Z1143,Z1143⟩,⟨(R u102 Z1979 102),Z5706,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6919 u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z579,(R Z4452 u90 90),(R Z7633 u92 92),Z579⟩,⟨(R Z1304 u90 90),Z5213,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2211 43),Z6122,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7050,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,(R Z7255 u92 92),(R u1 Z36 1)⟩,⟨Z905,Z4801,Z905,Z905⟩,⟨(R (R u93 Z1515 93) u125 125),Z5416,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u49 Z2499 49),Z6486,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R Z7368 u16 16),(R u1 Z200 1)⟩,⟨(R Z1041 u92 92),(R Z4952 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1753 u38 38),(R Z5558 u87 87),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨Z2674,Z6806,Z2674,Z2674⟩⟩,⟨⟨Z391,(R Z4204 u90 90),Z7484,Z391⟩,⟨Z1163,(R Z5097 u78 78),Z1163,Z1163⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R u126 Z2973 126),Z6940,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4570,Z7655,(R Z616 u92 92)⟩,⟨Z1323,(R Z5241 u90 90),Z1323,Z1323⟩,⟨(R u107 Z2235 107),Z6220,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3320,Z7109,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7295 u16 16),(R u65 Z68 65)⟩,⟨Z957,(R Z4828 u90 90),Z957,Z957⟩,⟨(R u126 (R u93 Z1554 93) 126),(R Z5440 u90 90),(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨(R u113 Z2520 113),Z6574,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3983,Z7406,(R Z270 u38 38)⟩,⟨Z1101,(R Z4981 u90 90),Z1101,Z1101⟩,⟨Z1833,(R Z5608 u90 90),Z1833,Z1833⟩,⟨(R Z2731 u125 125),Z6848,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z440 65),Z4256,Z7533,(R u65 Z440 65)⟩,⟨Z1209,(R Z5128 u78 78),Z1209,Z1209⟩,⟨Z2067,(R Z5966 u16 16),Z2067,Z2067⟩,⟨(R u107 Z3041 107),Z6969,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z696,Z4684,Z7721,Z696⟩,⟨Z1383,Z5278,Z1383,Z1383⟩,⟨(R u43 Z2251 43),Z6302,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3432,(R Z7174 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R Z7321 u16 16),(R u65 Z130 65)⟩,⟨Z993,Z4865,Z993,Z993⟩,⟨Z1604,Z5475,Z1604,Z1604⟩,⟨(R u113 Z2552 113),Z6724,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,Z4062,Z7426,Z335⟩,⟨Z1122,Z5023,Z1122,Z1122⟩,⟨Z1882,(R Z5642 u90 90),Z1882,Z1882⟩,⟨(R Z2834 u120 120),Z6892,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4368,Z7586,(R u43 Z519 43)⟩,⟨Z1244,(R Z5164 u78 78),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6052,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3102 u92 92),Z7001,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z774,(R Z4751 u78 78),Z7770,Z774⟩,⟨Z1418,Z5315,Z1418,Z1418⟩,⟨(R u45 Z2308 45),Z6350,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3467,Z7193,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,Z7235,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4781,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1439,Z5375,Z1439,Z1439⟩,⟨Z2435,Z6442,Z2435,Z2435⟩⟩,⟨⟨Z181,Z3826,(R (R Z7353 u16 16) u92 92),Z181⟩,⟨Z1021,(R Z4918 u78 78),Z1021,Z1021⟩,⟨Z1654,(R (R Z5518 u87 87) u90 90),Z1654,Z1654⟩,⟨Z2626,(R Z6774 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z379 u16 16),(R Z4156 u78 78),Z7455,(R Z379 u16 16)⟩,⟨Z1147,(R Z5078 u78 78),Z1147,Z1147⟩,⟨(R u102 Z1988 102),Z5758,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6925 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z589,Z4474,Z7640,Z589⟩,⟨Z1311,Z5219,Z1311,Z1311⟩,⟨(R u43 Z2217 43),Z6152,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7059 u16 16),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7263,(R u1 Z40 1)⟩,⟨Z922,Z4807,Z922,Z922⟩,⟨Z1519,(R Z5422 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2508 113),Z6518,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7380 u16 16),(R u65 Z226 65)⟩,⟨Z1065,Z4957,Z1065,Z1065⟩,⟨(R u102 Z1768 102),(R Z5571 u87 87),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2678,Z6813,Z2678,Z2678⟩⟩,⟨⟨Z396,Z4216,Z7503,Z396⟩,⟨Z1167,(R (R Z5105 u78 78) u87 87),Z1167,Z1167⟩,⟨Z2043,Z5815,Z2043,Z2043⟩,⟨(R u126 Z2984 126),Z6944,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u45 Z625 45),Z4580,Z7664,(R u45 Z625 45)⟩,⟨Z1327,Z5248,Z1327,Z1327⟩,⟨(R u107 Z2239 107),(R Z6244 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3327,Z7125,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7300 u16 16),Z88⟩,⟨Z970,(R Z4833 u90 90),Z970,Z970⟩,⟨Z1579,Z5447,Z1579,Z1579⟩,⟨(R u49 Z2524 49),Z6590,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3996 u87 87),Z7412,(R u102 Z286 102)⟩,⟨Z1105,(R Z4988 u90 90),Z1105,Z1105⟩,⟨Z1847,(R Z5614 u90 90),Z1847,Z1847⟩,⟨(R u126 Z2769 126),Z6852,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z472,(R Z4314 u87 87),Z7567,Z472⟩,⟨(R u56 Z1214 56),(R Z5135 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u102 Z2077 102),(R Z5992 u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3052,Z6974,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),Z4706,Z7727,(R Z747 u16 16)⟩,⟨Z1398,Z5292,Z1398,Z1398⟩,⟨(R u107 Z2271 107),(R Z6310 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3437,(R (R Z7178 u16 16) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3756,(R Z7326 u16 16),Z159⟩,⟨Z997,Z4886,Z997,Z997⟩,⟨(R u93 Z1611 93),Z5488,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2556 113),(R Z6732 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4084,Z7431,(R Z350 u87 87)⟩,⟨Z1127,Z5046,Z1127,Z1127⟩,⟨Z1887,Z5663,Z1887,Z1887⟩,⟨(R (R Z2838 u87 87) u120 120),Z6903,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4382 u87 87),Z7597,(R u107 Z542 107)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5177 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2175,(R Z6064 u92 92),Z2175,Z2175⟩,⟨(R u126 Z3202 126),Z7005,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z809,(R (R Z4755 u78 78) u90 90),Z7777,Z809⟩,⟨Z1422,Z5322,Z1422,Z1422⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,Z7200,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,Z7242,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6458,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z187,Z3830,(R (R Z7357 u16 16) u92 92),Z187⟩,⟨Z1028,Z4931,Z1028,Z1028⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5529 u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u56 Z2647 56),Z6782,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z383,(R Z4172 u78 78),Z7459,Z383⟩,⟨Z1152,(R Z5087 u78 78),Z1152,Z1152⟩,⟨(R (R u102 Z1994 102) u110 110),Z5771,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u113 Z2928 113),Z6932,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z4504,(R Z7646 u92 92),Z593⟩,⟨Z1315,(R Z5225 u87 87),Z1315,Z1315⟩,⟨(R u107 Z2226 107),Z6182,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7073,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7280,(R u1 Z44 1)⟩,⟨Z932,(R (R Z4813 u87 87) u90 90),Z932,Z932⟩,⟨Z1536,(R Z5428 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2512 113),(R Z6534 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7388 u16 16),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4963,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1784,(R Z5578 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z6822,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z401,Z4232,Z7510,Z401⟩,⟨Z1173,(R (R Z5112 u78 78) u87 87),Z1173,Z1173⟩,⟨Z2049,Z5846,Z2049,Z2049⟩,⟨(R u43 Z3005 43),(R Z6961 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4612,Z7675,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1333,Z5255,Z1333,Z1333⟩,⟨(R u43 Z2243 43),(R Z6258 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3359,Z7137,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z7305 u16 16),(R u65 Z115 65)⟩,⟨(R Z984 u87 87),Z4843,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1589,Z5453,Z1589,Z1589⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z308,Z4012,Z7417,Z308⟩,⟨Z1109,Z4997,Z1109,Z1109⟩,⟨Z1856,(R Z5622 u90 90),Z1856,Z1856⟩,⟨(R u126 (R u102 Z2780 102) 126),Z6869,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z500,Z4344,Z7571,Z500⟩,⟨Z1218,(R Z5151 u78 78),Z1218,Z1218⟩,⟨Z2084,Z6008,Z2084,Z2084⟩,⟨Z3067,Z6980,Z3067,Z3067⟩⟩,⟨⟨Z752,Z4734,(R Z7737 u92 92),Z752⟩,⟨(R Z1408 u92 92),Z5298,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2275 107),Z6326,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3454,(R Z7183 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z163,Z3761,(R Z7330 u16 16),Z163⟩,⟨Z1001,Z4895,Z1001,Z1001⟩,⟨Z1625,Z5494,Z1625,Z1625⟩,⟨(R u49 Z2579 49),Z6749,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z4100,Z7438,Z354⟩,⟨Z1133,(R (R Z5059 u78 78) u87 87),Z1133,Z1133⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5669,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2844 56),(R Z6907 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4404 u87 87),Z7601,(R u107 Z551 107)⟩,⟨Z1257,(R Z5184 u78 78),Z1257,Z1257⟩,⟨Z2180,Z6074,Z2180,Z2180⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7016,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z813,(R Z4761 u78 78),Z7791,Z813⟩,⟨Z1426,(R Z5333 u87 87),Z1426,Z1426⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6404,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3500,(R Z7217 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R Z7249 u92 92),(R u65 Z31 65)⟩,⟨Z894,Z4796,Z894,Z894⟩,⟨(R u93 Z1504 93),Z5405,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R Z2486 u128 128),Z6472,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z191,Z3847,(R Z7364 u16 16),Z191⟩,⟨(R Z1037 u92 92),(R Z4939 u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5545 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2663,Z6797,Z2663,Z2663⟩⟩,⟨⟨Z387,(R Z4188 u78 78),Z7477,Z387⟩,⟨Z1159,(R Z5092 u78 78),Z1159,Z1159⟩,⟨Z2020,Z5778,Z2020,Z2020⟩,⟨Z2962,(R Z6936 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z609,Z4564,(R Z7650 u92 92),Z609⟩,⟨Z1319,(R Z5232 u87 87),Z1319,Z1319⟩,⟨(R u107 Z2230 107),Z6198,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3283 64),Z7092,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7287,(R u65 Z64 65)⟩,⟨Z941,(R Z4821 u87 87),Z941,Z941⟩,⟨(R (R Z1543 u29 29) u62 62),(R Z5434 u90 90),(R (R Z1543 u29 29) u62 62),(R (R Z1543 u29 29) u62 62)⟩,⟨(R u113 Z2516 113),(R Z6556 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z249,(R Z3978 u78 78),Z7398,Z249⟩,⟨Z1097,(R Z4974 u87 87),Z1097,Z1097⟩,⟨(R u107 Z1819 107),(R Z5589 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),Z6833,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z4236,(R Z7526 u92 92),Z406⟩,⟨(R u56 Z1205 56),(R (R Z5120 u78 78) u90 90),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2057 56),Z5861,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u107 Z3031 107),Z6965,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z692 u16 16),Z4664,(R Z7694 u92 92),(R Z692 u16 16)⟩,⟨Z1367,Z5271,Z1367,Z1367⟩,⟨(R u43 Z2247 43),(R Z6286 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3393,Z7142,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7311 u16 16),(R u65 Z125 65)⟩,⟨Z989,Z4859,Z989,Z989⟩,⟨(R Z1594 u29 29),Z5468,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u49 Z2532 49),Z6716,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z328,Z4048,Z7421,Z328⟩,⟨Z1113,Z5015,Z1113,Z1113⟩,⟨Z1863,(R Z5635 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2797 56),(R Z6885 u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4352,Z7576,(R Z509 u90 90)⟩,⟨Z1222,(R Z5158 u78 78),Z1222,Z1222⟩,⟨Z2093,(R Z6038 u16 16),Z2093,Z2093⟩,⟨Z3092,Z6990,Z3092,Z3092⟩⟩,⟨⟨Z764,Z4742,(R Z7759 u92 92),Z764⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6338,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,Z7189,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z167,Z3793,(R Z7338 u16 16),Z167⟩,⟨Z1005,(R Z4906 u78 78),Z1005,Z1005⟩,⟨(R u64 Z1632 64),Z5502,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2603 113),Z6758,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,(R Z4124 u78 78),(R Z7444 u92 92),Z360⟩,⟨Z1138,(R Z5064 u78 78),Z1138,Z1138⟩,⟨(R u102 Z1972 102),Z5695,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6913,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4430 u90 90),Z7613,(R u107 Z558 107)⟩,⟨Z1278,(R Z5208 u87 87),Z1278,Z1278⟩,⟨(R Z2203 u110 110),Z6092,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u64 Z3220 64),Z7032,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z823,(R Z4767 u78 78),Z823,Z823⟩,⟨Z1430,(R Z5343 u90 90),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6416,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35882 ok35882)
