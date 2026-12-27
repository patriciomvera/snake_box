import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s16305 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 136355548954736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 131953275011240) (lf 127555295051826) (lf 131953275011240) (lf 131953275011240)) (lf 1810643) (lf 14093884494345342271550)) (node (node (lf 918828891447050372) (lf 828750301762093068) (lf 918828891447050372) (lf 918828891447050372)) (lf 69823350956063) (lf 15638241477) (lf 3539297)) (node (node (lf 1279072875734843404) (lf 93468420816916) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 8560262142083443769540) (lf 132507057873101) (lf 1835104)) (node (node (lf 8560118009301034107016) (lf 1062977066146562152) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1745107) (lf 139104664461525) (lf 8264916051025648255006))) (node (node (node (lf 13221568645) (lf 1826976) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974287270054) (lf 134156391448686) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 761941) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 90169349013516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1441187619047702576) (lf 16577781927) (lf 3277173)) (node (node (lf 123158188531870) (lf 828752502127525924) (lf 123158188531870) (lf 123158188531870)) (lf 100344237589254090412032012) (lf 9298240007367613317292) (lf 136353133035596)) (node (node (lf 33538393350181) (lf 8560081973902582349860) (lf 33538393350181) (lf 33538393350181)) (lf 729111) (lf 2089207) (lf 9298167906335885885470))) (node (node (node (lf 13356032135) (lf 747685508200841224) (lf 13356032135) (lf 13356032135)) (lf 136902151184553) (lf 2089183) (lf 3375425)) (node (node (lf 1253527) (lf 7674692288364302270476) (lf 1253527) (lf 1253527)) (lf 46734412161093) (lf 136904835915945) (lf 3359103)) (node (node (lf 26940786663461) (lf 846770199171924010) (lf 26940786663461) (lf 26940786663461)) (lf 100949364644900102929465358) (lf 62129856946281) (lf 7526983234382605828120)) (node (node (lf 103915728511141) (lf 6789194543922755797030) (lf 103915728511141) (lf 103915728511141)) (lf 1630359) (lf 1121530463204868280) (lf 9371954888128416448552))) (node (node (node (lf 2885804043) (lf 91268592222216) (lf 2885804043) (lf 2885804043)) (lf 1126004373065121946) (lf 1892581) (lf 3375445)) (node (node (lf 6789122479188201341064) (lf 747685508603494414) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 13490512007) (lf 16846266603) (lf 94568603549726)) (node (node (lf 97318121824421) (lf 1044936279357980728) (lf 97318121824421) (lf 97318121824421)) (lf 53331750395977) (lf 111830139851395719213236274) (lf 138548666662936)) (node (node (lf 7449436175) (lf 134151828045866) (lf 7449436175) (lf 7449436175)) (lf 16711885013) (lf 14020088513050675347548) (lf 136352864600136)))) (node (node (node (node (lf 1138823) (lf 139654620758136) (lf 1138823) (lf 1138823)) (node (lf 20536246323) (lf 104465953177656) (lf 20536246323) (lf 20536246323)) (lf 2056415) (lf 3162371)) (node (node (lf 113810124955787) (lf 936836692819181580) (lf 113810124955787) (lf 113810124955787)) (lf 17114341567) (lf 15906676901) (lf 3178857)) (node (node (lf 10551960982613777367054) (lf 8707709960891962720276) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8560262142083443769480) (lf 139104396091621) (lf 2080894)) (node (node (lf 128654404575370) (lf 15839002732) (lf 128654404575370) (lf 128654404575370)) (lf 64327135043605) (lf 1135041812513980628) (lf 116558836432926))) (node (node (node (lf 11074183301) (lf 14161313828) (lf 11074183301) (lf 11074183301)) (lf 1107989973884518550) (lf 15101305045) (lf 3359007)) (node (node (lf 117108257235091) (lf 8707628891700623392780) (lf 117108257235091) (lf 117108257235091)) (lf 106115691389105) (lf 66528037642313) (lf 3424633)) (node (node (lf 125905692598437) (lf 11007164452) (lf 125905692598437) (lf 125905692598437)) (lf 114912724033677) (lf 7584211023) (lf 136353267253326)) (node (node (lf 59927477755949) (lf 6936804524210208047140) (lf 59927477755949) (lf 59927477755949)) (lf 974871) (lf 13872496543863466164312) (lf 105564391079976))) (node (node (node (lf 9740205152082650513412) (lf 936836692550746120) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12819341467) (lf 1585320401457348688) (lf 3522881)) (node (node (lf 1302679) (lf 103363488743436) (lf 1302679) (lf 1302679)) (lf 117111747322053) (lf 136905372803273) (lf 3473791)) (node (node (lf 26940786663433) (lf 1098971778305130538) (lf 26940786663433) (lf 26940786663433)) (lf 131405532717199) (lf 13577312604388730732592) (lf 9371657641756916432920)) (node (node (lf 6936768500368374268044) (lf 7010591501604692099110) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510288981) (lf 8523833451) (lf 123156845821996))) (node (node (node (lf 13624254603) (lf 104462731952136) (lf 13624254603) (lf 13624254603)) (lf 4362575917) (lf 1990887) (lf 3490133)) (node (node (lf 7969822190145161576584) (lf 6936768483318561112078) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1646665) (lf 16040943819) (lf 138549069316126)) (node (node (lf 101716705222823) (lf 882808891795603516) (lf 101716705222823) (lf 101716705222823)) (lf 123709085573325) (lf 2007157) (lf 9298113859841822457880)) (node (node (lf 4362477613) (lf 8560136023695180660784) (lf 4362477613) (lf 4362477613)) (lf 15101272217) (lf 139104664527069) (lf 138552156323916)))) (node (node (node (node (lf 1089541) (lf 9372081019704308629600) (lf 1089541) (lf 1089541)) (node (lf 12416606375) (lf 127555966140476) (lf 12416606375) (lf 12416606375)) (lf 1663131) (lf 3211529)) (node (node (lf 113259295359110) (lf 10738565132) (lf 113259295359110) (lf 113259295359110)) (lf 2089151) (lf 9003074085041038983332) (lf 3178861)) (node (node (lf 8191210140077751713934) (lf 8781695095570539806740) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15772262603) (lf 139104396091565) (lf 113263120072776)) (node (node (lf 26941055131661) (lf 8560036937906308562980) (lf 26941055131661) (lf 26941055131661)) (lf 134705007206549) (lf 8523800691) (lf 138549069316126))) (node (node (node (lf 1006706695) (lf 1044957720908464176) (lf 1006706695) (lf 1006706695)) (lf 66524816023577) (lf 16980353237) (lf 3162407)) (node (node (lf 954846693886673028) (lf 8560081960708442816524) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115557105825) (lf 108807751488355205487820840) (lf 3219847)) (node (node (lf 125355601207428) (lf 846768000148668454) (lf 125355601207428) (lf 125355601207428)) (lf 121509793800333) (lf 132507192090831) (lf 138554572243056)) (node (node (lf 59926403915789) (lf 8560136017098110894116) (lf 59926403915789) (lf 59926403915789)) (lf 2023641) (lf 13872496542763149099064) (lf 123156577386536))) (node (node (node (lf 92919001325701) (lf 10738532360) (lf 92919001325701) (lf 92919001325701)) (lf 12684976283) (lf 1013431976714764496) (lf 3260741)) (node (node (lf 10330428896601853558792) (lf 8707800028486463782924) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 125908377182341) (lf 9150666052579048063176) (lf 1245208)) (node (node (lf 26940786647049) (lf 936845490254381104) (lf 26940786647049) (lf 26940786647049)) (lf 8781650092566125265038) (lf 132507057856689) (lf 94568200896536)) (node (node (lf 8707709976289488437388) (lf 96768432144426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510288969) (lf 2072827) (lf 116561118134336))) (node (node (node (lf 11476885643) (lf 6493920523659648335884) (lf 11476885643) (lf 11476885643)) (lf 12953559213) (lf 7315726437) (lf 3391835)) (node (node (lf 10671579275) (lf 792721505279934484) (lf 10671579275) (lf 10671579275)) (lf 99135754527527676485877768) (lf 1941613) (lf 136350717116456)) (node (node (lf 101716705222821) (lf 1098981673909780540) (lf 101716705222821) (lf 101716705222821)) (lf 123709085556937) (lf 68727597867093) (lf 9298275989428408090648)) (node (node (lf 7583834161) (lf 8560145030894435418160) (lf 7583834161) (lf 7583834161)) (lf 1007709) (lf 1139548161054572732) (lf 131955623329876)))) (node (node (node (node (lf 4630683653) (lf 14966439950) (lf 4630683653) (lf 4630683653)) (node (lf 12416508055) (lf 130854635290686) (lf 12416508055) (lf 12416508055)) (lf 8389402717) (lf 3408153)) (node (node (lf 3422724115) (lf 6936714439023520940044) (lf 3422724115) (lf 3422724115)) (lf 35738356260921) (lf 16577798375) (lf 3482023)) (node (node (lf 123708011454617) (lf 134150351650836) (lf 123708011454617) (lf 123708011454617)) (lf 1679437) (lf 9298240007368016167084) (lf 136352864600136)) (node (node (lf 59926403964965) (lf 6936741473815424745508) (lf 59926403964965) (lf 59926403964965)) (lf 9003002018649834406036) (lf 16712130791) (lf 9371846796239801221150))) (node (node (node (lf 13355786375) (lf 76974940848136) (lf 13355786375) (lf 13355786375)) (lf 16711688377) (lf 1040479) (lf 3227955)) (node (node (lf 2080579607) (lf 6936804511016068513804) (lf 2080579607) (lf 2080579607)) (lf 869299194305118368) (lf 108807751488355205353373736) (lf 3441021)) (node (node (lf 15503532199) (lf 11141382182) (lf 15503532199) (lf 15503532199)) (lf 8117504253868195217548) (lf 1080995317913796814) (lf 6198817661073102192664)) (node (node (lf 130304007577771) (lf 8707800041680603316260) (lf 130304007577771) (lf 130304007577771)) (lf 1728663) (lf 1121531563521933496) (lf 9298113868637915480104))) (node (node (node (lf 900812293645844612) (lf 90169080578056) (lf 900812293645844612) (lf 900812293645844612)) (lf 16845791403) (lf 1013431976446263456) (lf 3457357)) (node (node (lf 10330573028832560971784) (lf 129751768203276) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1026937276964839556) (lf 9150666052578913616040) (lf 131951596797976)) (node (node (lf 57727112224777) (lf 11812470832) (lf 57727112224777) (lf 57727112224777)) (lf 53331750412365) (lf 1085498367650955440) (lf 116558433779736)) (node (node (lf 4228210727) (lf 107763548586026) (lf 4228210727) (lf 4228210727)) (lf 5973286937) (lf 2056435) (lf 139650862661696))) (node (node (node (lf 94567463469188) (lf 738678309214519308) (lf 94567463469188) (lf 94567463469188)) (lf 138551351550124) (lf 7315693637) (lf 3440993)) (node (node (lf 4093861909) (lf 1044923084413141012) (lf 4093861909) (lf 4093861909)) (lf 114912455614601) (lf 68726792233005) (lf 1638472)) (node (node (lf 128105521160357) (lf 1062957274937262148) (lf 128105521160357) (lf 128105521160357)) (lf 1080987069898670284) (lf 139104664576213) (lf 8264898036627138740254)) (node (node (lf 132503030833321) (lf 127555160834096) (lf 132503030833321) (lf 132503030833321)) (lf 1007691) (lf 2089087) (lf 131956428636256))))) (node (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (node (lf 131954281685164) (lf 8707709980683172020280) (lf 131954281685164) (lf 131954281685164)) (lf 1810635) (lf 1148555360443547838)) (node (node (lf 112161729912964) (lf 846764700271607820) (lf 112161729912964) (lf 112161729912964)) (lf 8523341855) (lf 15638241445) (lf 3162467)) (node (node (lf 1302559) (lf 6936768486617095995412) (lf 1302559) (lf 1302559)) (lf 7969930299079227113608) (lf 132507057873069) (lf 1966192)) (node (node (lf 1400875) (lf 1099005863165591656) (lf 1400875) (lf 1400875)) (lf 1990867) (lf 1135043461982863588) (lf 105563719991326))) (node (node (node (lf 10000375941) (lf 1004393987374891044) (lf 10000375941) (lf 10000375941)) (lf 1107989974287270038) (lf 8389369933) (lf 3391773)) (node (node (lf 1220629) (lf 6494019602851450667020) (lf 1220629) (lf 1220629)) (lf 1441187619047669808) (lf 15503777959) (lf 3252619)) (node (node (lf 123158188531864) (lf 846766900637040676) (lf 123158188531864) (lf 123158188531864)) (lf 130305886871749) (lf 1957999) (lf 138552156323916)) (node (node (lf 26941055082509) (lf 8707655926492527198244) (lf 26941055082509) (lf 26941055082509)) (lf 778263) (lf 2023655) (lf 9371954882630858309662))) (node (node (node (lf 7305658333200028598407) (lf 765699906710355976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 136902151184537) (lf 1826975) (lf 3408193)) (node (node (lf 10671546515) (lf 8560136003903971360780) (lf 10671546515) (lf 10671546515)) (lf 11953940561512800755716) (lf 136905372803301) (lf 3383707)) (node (node (lf 31338833174565) (lf 882798996190953514) (lf 31338833174565) (lf 31338833174565)) (lf 100949364644900102929432590) (lf 62129722695729) (lf 7822131139562495524888)) (node (node (lf 130304007577765) (lf 6936768496512700645414) (lf 130304007577765) (lf 130304007577765)) (lf 2023575) (lf 2056315) (lf 105564659515436))) (node (node (node (lf 9597722763) (lf 8560081958509419560968) (lf 9597722763) (lf 9597722763)) (lf 1126003272882405530) (lf 1925349) (lf 3391829)) (node (node (lf 7969714099905612644488) (lf 765699907113009166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 15503843527) (lf 15906726091) (lf 1294366)) (node (node (lf 101716168335525) (lf 1062950677867495480) (lf 101716168335525) (lf 101716168335525)) (lf 62127843418185) (lf 16846332147) (lf 139648178307096)) (node (node (lf 7449600039) (lf 97868346441776) (lf 7449600039) (lf 7449600039)) (lf 14564368537) (lf 14020088513050675216444) (lf 138551887888456)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (node (lf 168232929878034) (lf 104466221613116) (lf 168232929878034) (lf 168232929878034)) (lf 1826971) (lf 3350935)) (node (node (lf 113810124955783) (lf 1044923083876270092) (lf 113810124955783) (lf 113810124955783)) (lf 12953575583) (lf 16443547845) (lf 3211625)) (node (node (lf 88521357615247) (lf 9002857866071852417044) (lf 88521357615247) (lf 88521357615247)) (lf 8560262142083443753096) (lf 132507057823949) (lf 136352327729216)) (node (node (lf 1417261) (lf 16375873652) (lf 1417261) (lf 1417261)) (lf 102762974726248130400632900) (lf 1135043461982748884) (lf 123155906297886))) (node (node (node (lf 13221666949) (lf 14966620196) (lf 13221666949) (lf 13221666949)) (lf 1515577) (lf 15101305037) (lf 3408159)) (node (node (lf 117108257235077) (lf 93467883945996) (lf 117108257235077) (lf 117108257235077)) (lf 106115691323553) (lf 66528037642281) (lf 3449251)) (node (node (lf 94569275629700) (lf 765703206855852070) (lf 94569275629700) (lf 94569275629700)) (lf 121510062301325) (lf 8523735147) (lf 131956428636256)) (node (node (lf 59926672416781) (lf 8707691955289546227748) (lf 59926672416781) (lf 59926672416781)) (lf 103367511432038938879508502) (lf 13872496543863466164280) (lf 109962437656616))) (node (node (node (lf 79791760605869319544422404) (lf 1044923083607834632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12685041835) (lf 1585320401457315920) (lf 3547567)) (node (node (lf 1237127) (lf 104463000387596) (lf 1237127) (lf 1237127)) (lf 125908377215173) (lf 136905372803241) (lf 3506559)) (node (node (lf 57727649128487) (lf 11409817642) (lf 57727649128487) (lf 57727649128487)) (lf 8781650092566125297862) (lf 132507192107241) (lf 92369177608216)) (node (node (lf 8707709976289488486564) (lf 101166210285606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5973385289) (lf 17114833147) (lf 131952938975276))) (node (node (node (lf 10403045515) (lf 720654015100207116) (lf 10403045515) (lf 10403045515)) (lf 8389140541) (lf 1990891) (lf 3539285)) (node (node (lf 7969822190145161560200) (lf 134149948997646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 57729796874309) (lf 16040943787) (lf 139648580960286)) (node (node (lf 97318121824393) (lf 936852087324147772) (lf 97318121824393) (lf 97318121824393)) (lf 132505178595533) (lf 68727597867123) (lf 9371900836136794882072)) (node (node (lf 7583703085) (lf 8707709976285125509168) (lf 7583703085) (lf 7583703085)) (lf 16711885001) (lf 139104664527037) (lf 139651667968076)))) (node (node (node (node (lf 872488965) (lf 9372081032898448162936) (lf 872488965) (lf 872488965)) (node (lf 12416606359) (lf 9003074060844199149628) (lf 12416606359) (lf 12416606359)) (lf 2056347) (lf 3293449)) (node (node (lf 113260302033034) (lf 6272631652368769122316) (lf 113260302033034) (lf 113260302033034)) (lf 17114325151) (lf 7449944167) (lf 3285391)) (node (node (lf 106113677910169) (lf 8781713109969049321492) (lf 106113677910169) (lf 106113677910169)) (lf 13758980235) (lf 139104127590605) (lf 116561655005256)) (node (node (lf 59926672416811) (lf 91270471270436) (lf 59926672416811) (lf 59926672416811)) (lf 134704470204565) (lf 8523800679) (lf 139648580960286))) (node (node (node (lf 2617319431) (lf 14161510460) (lf 2617319431) (lf 2617319431)) (lf 66524279021593) (lf 16980353229) (lf 3326247)) (node (node (lf 116558232961156) (lf 8707655913298387664908) (lf 116558232961156) (lf 116558232961156)) (lf 106115288670369) (lf 108807456308923179341512744) (lf 3375485)) (node (node (lf 125355869642884) (lf 1044926383753330726) (lf 125355869642884) (lf 125355869642884)) (lf 130305886822541) (lf 132507192058063) (lf 138555109113976)) (node (node (lf 59927477723149) (lf 8707709969688055742500) (lf 59927477723149) (lf 59927477723149)) (lf 1777815) (lf 136905775554793) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 6125057697579801018376) (lf 110512261243017) (lf 110512261243017)) (lf 12819259563) (lf 8302034753247350751392) (lf 3293509)) (node (node (lf 10330573011789929414664) (lf 114358605185036) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1026937276964864197) (lf 9150666052579048063144) (lf 109961363914776)) (node (node (lf 57727649128485) (lf 1044931881311469616) (lf 57727649128485) (lf 57727649128485)) (lf 8781650092016033906830) (lf 132507057660081) (lf 8264916047727113371672)) (node (node (lf 3288653839) (lf 8707691958588081111082) (lf 3288653839) (lf 3288653839)) (lf 8120967257) (lf 17114816755) (lf 123158187999296))) (node (node (node (lf 13624500363) (lf 6936642381429482881036) (lf 13624500363) (lf 13624500363)) (lf 16980123837) (lf 7852597349) (lf 3318163)) (node (node (lf 1302683) (lf 828750302298963988) (lf 1302683) (lf 1302683)) (lf 128106595147973) (lf 68727060930637) (lf 139649252048936)) (node (node (lf 97318121808009) (lf 12617777212) (lf 97318121808009) (lf 97318121808009)) (lf 132506252353741) (lf 13724936103172250681444) (lf 9372080980121890029592)) (node (node (lf 62126769446957) (lf 8707718983484380266544) (lf 62126769446957) (lf 62126769446957)) (lf 761883) (lf 1139548160517701820) (lf 136353669906516)))) (node (node (node (node (lf 9463472261) (lf 14161182740) (lf 9463472261) (lf 9463472261)) (node (lf 16577405095) (lf 130855037943876) (lf 16577405095) (lf 16577405095)) (lf 794717) (lf 3424537)) (node (node (lf 10134659219) (lf 7674584201973245181964) (lf 10134659219) (lf 10134659219)) (lf 35738222010417) (lf 15638257863) (lf 3391859)) (node (node (lf 105563922088088) (lf 747687708834709540) (lf 105563922088088) (lf 105563922088088)) (lf 59928551710789) (lf 8855504637150434525356) (lf 113263388508236)) (node (node (lf 33538124898317) (lf 8707628904894762926116) (lf 33538124898317) (lf 33538124898317)) (lf 9002984002601856041108) (lf 2040055) (lf 9298077834343338311710))) (node (node (node (lf 11208351879) (lf 720654014831771656) (lf 11208351879) (lf 11208351879)) (lf 12416524441) (lf 778271) (lf 3326259)) (node (node (lf 10268893331) (lf 8707691942095406694412) (lf 10268893331) (lf 10268893331)) (lf 869299194305052832) (lf 136905372803303) (lf 3473789)) (node (node (lf 15503515783) (lf 792727003643379754) (lf 15503515783) (lf 15503515783)) (lf 8707854109071898132620) (lf 1144046262788374734) (lf 6346391613663047041048)) (node (node (lf 130303739125925) (lf 127554355527716) (lf 130303739125925) (lf 130303739125925)) (lf 1827015) (lf 1121531563521802424) (lf 9371900844932887904296))) (node (node (node (lf 7379454317793297612932) (lf 6494001586253917896712) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 855787295240175770) (lf 843877) (lf 3359055)) (node (node (lf 88520954912905) (lf 130851279847436) (lf 88520954912905) (lf 88520954912905)) (lf 5302198343) (lf 7449976939) (lf 136349643374616)) (node (node (lf 31339370061833) (lf 1044932980823097394) (lf 31339370061833) (lf 31339370061833)) (lf 62127843434573) (lf 1085497268139327664) (lf 123155503644696)) (node (node (lf 2886000655) (lf 8707908131370195288106) (lf 2886000655) (lf 2886000655)) (lf 8120901657) (lf 2056427) (lf 112163608428616))) (node (node (node (lf 112159649513604) (lf 747685508469276684) (lf 112159649513604) (lf 112159649513604)) (lf 1564735) (lf 7852564549) (lf 3473761)) (node (node (lf 4093812749) (lf 1062937482922655764) (lf 4093812749) (lf 4093812749)) (lf 128107132035269) (lf 110016824881924623630630956) (lf 1671244)) (node (node (lf 128104447385737) (lf 1098986071956291652) (lf 128104447385737) (lf 128104447385737)) (lf 1080987069898653896) (lf 139104933028069) (lf 9297915704756752678942)) (node (node (lf 132504104607917) (lf 9003074054247129382960) (lf 132504104607917) (lf 132504104607917)) (lf 1007643) (lf 14093884496544902529118) (lf 136354475212896))))) (node (node (node (node (node (lf 1138821) (lf 139654083887216) (lf 1138821) (lf 1138821)) (node (lf 131954281685160) (lf 103366441533496) (lf 131954281685160) (lf 131954281685160)) (lf 2056413) (lf 1148555359906676926)) (node (node (lf 1171471) (lf 855771899526365196) (lf 1171471) (lf 1171471)) (lf 1581247) (lf 16443613413) (lf 3195235)) (node (node (lf 10551960982613777399830) (lf 8707655917696434176020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8560226109437932765320) (lf 139104127639757) (lf 2031736)) (node (node (lf 11611234443) (lf 15570567272) (lf 11611234443) (lf 11611234443)) (lf 1728659) (lf 1135043461982863572) (lf 109961766567966))) (node (node (node (lf 11074117765) (lf 1004399484933111844) (lf 11074117765) (lf 11074117765)) (lf 1107986675349635222) (lf 761933) (lf 3440925)) (node (node (lf 5704425491) (lf 6789167508031340363788) (lf 5704425491) (lf 5704425491)) (lf 1441187618913452080) (lf 9076870068535266164902) (lf 3375481)) (node (node (lf 1351717) (lf 936838893184614436) (lf 1351717) (lf 1351717)) (lf 130305886871693) (lf 69826572574799) (lf 123159127523406)) (node (node (lf 59926672416805) (lf 96768029491236) (lf 59926672416805) (lf 59926672416805)) (lf 974919) (lf 2039929) (lf 9372080983420424912926))) (node (node (node (lf 1122313) (lf 792721504474628104) (lf 1122313) (lf 1122313)) (lf 136901614182553) (lf 1843297) (lf 3440961)) (node (node (lf 1237139) (lf 8707709956493916209164) (lf 1237139) (lf 1237139)) (lf 11953940565910847266820) (lf 132506789388457) (lf 3408255)) (node (node (lf 22542605918217) (lf 1044928582776586282) (lf 22542605918217) (lf 22542605918217)) (lf 131405666967695) (lf 13577312605488510992464) (lf 8264852997332330070040)) (node (node (lf 130304007577741) (lf 8560081975002093977638) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002143725928598) (lf 8523849851) (lf 112161729380396))) (node (node (node (lf 10403029131) (lf 96766150443016) (lf 10403029131) (lf 10403029131)) (lf 1126004372394033306) (lf 1990885) (lf 3424597)) (node (node (lf 7969822190145161576596) (lf 792721504877281294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13893165191) (lf 15906726059) (lf 112160789856286)) (node (node (lf 92919941079177) (lf 1098979474886524984) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192781) (lf 16443662515) (lf 7822338305145354944536)) (node (node (lf 11142328850567661961230) (lf 101166881374256) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 15101272265) (lf 14020088513050138345532) (lf 139651399532616)))) (node (node (node (node (lf 1204363) (lf 9298113886230101524552) (lf 1204363) (lf 1204363)) (node (lf 1466515) (lf 8707746011679214305340) (lf 1466515) (lf 1466515)) (lf 2056403) (lf 3547567)) (node (node (lf 86871016292486) (lf 1062937482385784844) (lf 86871016292486) (lf 86871016292486)) (lf 17114341567) (lf 16443547813) (lf 3309929)) (node (node (lf 8191210140627843104918) (lf 103364025614356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5302231115) (lf 132507057823917) (lf 139650862661696)) (node (node (lf 26941055131685) (lf 6494001601647080685604) (lf 26941055131685) (lf 26941055131685)) (lf 102762089264516544363790356) (lf 2023543) (lf 131951999451166))) (node (node (node (lf 13221798021) (lf 1004399485067329574) (lf 13221798021) (lf 13221798021)) (lf 35737953443865) (lf 16980386013) (lf 3490079)) (node (node (lf 83572884127876) (lf 6936768482219049484300) (lf 83572884127876) (lf 83572884127876)) (lf 106115557171377) (lf 62129453998121) (lf 3506553)) (node (node (lf 125355869667493) (lf 792724804620124198) (lf 125355869667493) (lf 125355869667493)) (lf 130306155323533) (lf 8523735143) (lf 136354475212896)) (node (node (lf 33538124849165) (lf 101166076067876) (lf 33538124849165) (lf 33538124849165)) (lf 1777875) (lf 13872496543863466033208) (lf 112161460944936))) (node (node (node (lf 92919001325703) (lf 1062937482117349384) (lf 92919001325703) (lf 92919001325703)) (lf 12685041819) (lf 123709890961617) (lf 3178821)) (node (node (lf 1253401) (lf 8707745985290935238668) (lf 1253401) (lf 1253401)) (lf 125908377247941) (lf 132506789159081) (lf 86871619387416)) (node (node (lf 57727112241161) (lf 828759099197292592) (lf 57727112241161) (lf 57727112241161)) (lf 8191291231262545068174) (lf 132507192107185) (lf 8264898033328603856920)) (node (node (lf 8707709976289488486540) (lf 6936768498711723900970) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8120901717) (lf 16980599027) (lf 138550008840236))) (node (node (node (lf 11476787339) (lf 78074720927756) (lf 11476787339) (lf 11476787339)) (lf 8389107757) (lf 133056612319460) (lf 3424599)) (node (node (lf 253979) (lf 738678309751390228) (lf 253979) (lf 253979)) (lf 57729259970569) (lf 15772246187) (lf 1376296)) (node (node (lf 128104984289447) (lf 1044938478381236284) (lf 128104984289447) (lf 128104984289447)) (lf 123709085573321) (lf 68727329415253) (lf 9298167903037351002136)) (node (node (lf 4362477609) (lf 9002857881465015205936) (lf 4362477609) (lf 4362477609)) (lf 14564270233) (lf 1139548161054703836) (lf 138552290541646)))) (node (node (node (node (lf 1409359877) (lf 14161117196) (lf 1409359877) (lf 1409359877)) (node (lf 16577405107) (lf 129754989428796) (lf 16577405107) (lf 16577405107)) (lf 9224371956932425629850) (lf 3326217)) (node (node (lf 113260302033030) (lf 6493992581253686394892) (lf 113260302033030) (lf 113260302033030)) (lf 17114325151) (lf 7047274535) (lf 3375473)) (node (node (lf 123705863954585) (lf 129752305074196) (lf 123705863954585) (lf 123705863954585)) (lf 15772278987) (lf 139104127590573) (lf 123158724870216)) (node (node (lf 33538124898341) (lf 6494019616045590200356) (lf 33538124898341) (lf 33538124898341)) (lf 9003002018649834406084) (lf 16712130803) (lf 8265042151815214858270))) (node (node (node (lf 9597689991) (lf 14966816828) (lf 9597689991) (lf 9597689991)) (lf 12953526441) (lf 794719) (lf 3359023)) (node (node (lf 116558434312324) (lf 9002803818478277361676) (lf 116558434312324) (lf 116558434312324)) (lf 7121298999747529801888) (lf 108807751456828358694338600) (lf 3391869)) (node (node (lf 1324114368224616454) (lf 1062940782262845478) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 130306960629901) (lf 9372026984762366017742) (lf 139654620758136)) (node (node (lf 97318390292645) (lf 103365099356196) (lf 97318390292645) (lf 97318390292645)) (lf 1728711) (lf 136905641238713) (lf 136350717116456))) (node (node (node (lf 756688309476966532) (lf 6493992579054663139336) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819259547) (lf 1013431976714764448) (lf 3342661)) (node (node (lf 10330573028832560988180) (lf 127552744914956) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1026932878649892996) (lf 8855486620552901755048) (lf 112160387203096)) (node (node (lf 31338833158153) (lf 1062946279820984368) (lf 31338833158153) (lf 31338833158153)) (lf 1712209) (lf 132506789224625) (lf 105563317338136)) (node (node (lf 7449600049) (lf 8707709972986590625834) (lf 7449600049) (lf 7449600049)) (lf 6510288921) (lf 17114816747) (lf 136352327729216))) (node (node (node (lf 1155085) (lf 8707529812508821061644) (lf 1155085) (lf 1155085)) (lf 16980091053) (lf 7047258181) (lf 3375457)) (node (node (lf 1269907) (lf 846764700808478740) (lf 1269907) (lf 1269907)) (lf 110514274869385) (lf 68727060930605) (lf 1409068)) (node (node (lf 128104984289445) (lf 12751994942) (lf 128104984289445) (lf 128104984289445)) (lf 132506252353737) (lf 13724936103172250566740) (lf 92369580261406)) (node (node (lf 62126769446953) (lf 8707746005082144538672) (lf 62126769446953) (lf 62126769446953)) (lf 680011) (lf 9335178535360133824700) (lf 138552693194836)))) (node (node (node (node (lf 10000343173) (lf 14966489108) (lf 10000343173) (lf 10000343173)) (node (lf 12013854871) (lf 134155988795496) (lf 12013854871) (lf 12013854871)) (lf 6241820749) (lf 3490073)) (node (node (lf 10403094675) (lf 8560027917512914272268) (lf 10403094675) (lf 10403094675)) (lf 11806208975238779568176) (lf 15638257831) (lf 3178869)) (node (node (lf 123156108132504) (lf 765702107344224292) (lf 123156108132504) (lf 123156108132504)) (lf 44535388872717) (lf 9298240007368015970476) (lf 123158993305676)) (node (node (lf 59927477723179) (lf 93469494558756) (lf 59927477723179) (lf 59927477723179)) (lf 9003002017000365523092) (lf 2023667) (lf 9371864810638310735902))) (node (node (node (lf 13355835527) (lf 720657313366704136) (lf 13355835527) (lf 13355835527)) (lf 16711622825) (lf 1843423) (lf 3244349)) (node (node (lf 10671562903) (lf 101164465455116) (lf 10671562903) (lf 10671562903)) (lf 869298094524989600) (lf 132506789404841) (lf 3506557)) (node (node (lf 126455112851590) (lf 801734202898137130) (lf 126455112851590) (lf 126455112851590)) (lf 8707854107422429315212) (lf 1144046262788341966) (lf 86871619387416)) (node (node (lf 130304812884139) (lf 129753378816036) (lf 130304812884139) (lf 130304812884139)) (lf 2023647) (lf 9187586568371679461560) (lf 8855446054063609479208))) (node (node (node (lf 900812294652502150) (lf 7010510420318724866056) (lf 900812294652502150) (lf 900812294652502150)) (lf 1126004373065187498) (lf 942183) (lf 3440975)) (node (node (lf 101715631349909) (lf 134149814779916) (lf 101715631349909) (lf 101715631349909)) (lf 13893181639) (lf 7449960523) (lf 138548666662936)) (node (node (lf 57727649128457) (lf 846777895753318456) (lf 57727649128457) (lf 57727649128457)) (lf 62127843434569) (lf 1990771) (lf 131951596797976)) (node (node (lf 4228210703) (lf 9003074050948594499626) (lf 4228210703) (lf 4228210703)) (lf 15101272277) (lf 2072701) (lf 116561655005256))) (node (node (node (lf 918828891447050372) (lf 765699906978791436) (lf 918828891447050372) (lf 918828891447050372)) (lf 4362592287) (lf 15906709733) (lf 3490145)) (node (node (lf 1279072873453092876) (lf 10738630676) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 128107668971721) (lf 110016382146554406048989228) (lf 1687630)) (node (node (lf 101716705222793) (lf 13154648132) (lf 101716705222793) (lf 101716705222793)) (lf 696403) (lf 139104933028053) (lf 9371702681051725103134)) (node (node (lf 132504104607913) (lf 129754184122416) (lf 132504104607913) (lf 132504104607913)) (lf 104576584825608356753915930) (lf 14093884496544902398014) (lf 138553498501216))))) (node (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (node (lf 20535730194) (lf 8707718987882426777656) (lf 20535730194) (lf 20535730194)) (lf 1810587) (lf 1148553160883421374)) (node (node (lf 5301854223) (lf 882793497290637324) (lf 5301854223) (lf 5301854223)) (lf 12953575583) (lf 15906676933) (lf 3342691)) (node (node (lf 10551960982613777399822) (lf 96766955749396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8560262138234951729288) (lf 139104127639725) (lf 2064508)) (node (node (lf 15772000427) (lf 1099008062188847212) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 1117027414004498644) (lf 112160789856286))) (node (node (node (lf 13221601413) (lf 1044957720103157796) (lf 13221601413) (lf 13221601413)) (lf 1107989974287171734) (lf 1024093) (lf 3490077)) (node (node (lf 5704458261) (lf 6936741460621285212172) (lf 5704458261) (lf 5704458261)) (lf 106115691421873) (lf 1908841) (lf 3408249)) (node (node (lf 95119098552453) (lf 1062939682751217700) (lf 95119098552453) (lf 95119098552453)) (lf 130306155323589) (lf 8523751535) (lf 131955220676686)) (node (node (lf 33538393350157) (lf 97867541135396) (lf 33538393350157) (lf 33538393350157)) (lf 581655) (lf 66528306077753) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 828750301493657608) (lf 40134926082057) (lf 40134926082057)) (lf 12819341491) (lf 1585320401457348696) (lf 3506497)) (node (node (lf 10671546503) (lf 9002857861673805905932) (lf 10671546503) (lf 10671546503)) (lf 11953940565911115702276) (lf 136904835899561) (lf 3441023)) (node (node (lf 57727112241189) (lf 1062942981286101034) (lf 57727112241189) (lf 57727112241189)) (lf 113813078204559) (lf 13577312605488242360368) (lf 9297870665461944008728)) (node (node (lf 103915460010125) (lf 96768163708966) (lf 103915460010125) (lf 103915460010125)) (lf 1777753) (lf 8523833459) (lf 113261241024556))) (node (node (node (lf 11476770955) (lf 101164197019656) (lf 11476770955) (lf 11476770955)) (lf 1548349) (lf 1925351) (lf 3473749)) (node (node (lf 7969822186296669536392) (lf 93468018163726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1035941177416278150) (lf 16846282987) (lf 136350046027806)) (node (node (lf 128104447402149) (lf 12349341752) (lf 128104447402149) (lf 128104447402149)) (lf 62128917192777) (lf 9224480056519836713138) (lf 9150539907251877609496)) (node (node (lf 1450033) (lf 7231970450385677025328) (lf 1450033) (lf 1450033)) (lf 16711950553) (lf 139105067245805) (lf 123158993305676)))) (node (node (node (node (lf 80273610948740) (lf 9372081009808703979598) (lf 80273610948740) (lf 80273610948740)) (node (lf 1990835) (lf 8707800054874742849596) (lf 1990835) (lf 1990835)) (lf 2056395) (lf 3178761)) (node (node (lf 927828394254614662) (lf 1071944681640542220) (lf 927828394254614662) (lf 927828394254614662)) (lf 1564831) (lf 15369543845) (lf 3342697)) (node (node (lf 8191210140627843104910) (lf 104463537258516) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13893214411) (lf 139104396091597) (lf 112163608428616)) (node (node (lf 33538393350187) (lf 7010510435711887654948) (lf 33538393350187) (lf 33538393350187)) (lf 102762974726248130400632852) (lf 8523817079) (lf 136350046027806))) (node (node (node (lf 7231862348606289805445) (lf 1044957720237375526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 66524816023593) (lf 14832804045) (lf 3522847)) (node (node (lf 116558434312338) (lf 7231916387398939181068) (lf 116558434312338) (lf 116558434312338)) (lf 106115557171361) (lf 66527500509225) (lf 3187075)) (node (node (lf 1026915284316102788) (lf 828753601639153702) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 130306960629957) (lf 8523735119) (lf 136355548954736)) (node (node (lf 59927477723173) (lf 7674692301558441803812) (lf 59927477723173) (lf 59927477723173)) (lf 1777863) (lf 13872496543862660726840) (lf 116559507521576))) (node (node (node (lf 110511187370119) (lf 1098966279136378888) (lf 110511187370119) (lf 110511187370119)) (lf 16845873331) (lf 123709890896033) (lf 3195205)) (node (node (lf 31337759285257) (lf 107761535320076) (lf 31337759285257) (lf 31337759285257)) (lf 117111747289221) (lf 136904835670185) (lf 92369177608216)) (node (node (lf 31339370061861) (lf 855780696961564720) (lf 31339370061861) (lf 31339370061861)) (lf 8781650092566125297806) (lf 132507057856721) (lf 9371702677753190219800)) (node (node (lf 8707709974640019669132) (lf 8707655929791062081578) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973385241) (lf 16980599019) (lf 139649520484396))) (node (node (node (lf 13624270987) (lf 720657313635139596) (lf 13624270987) (lf 13624270987)) (lf 1423205656265465900) (lf 1876069) (lf 3359067)) (node (node (lf 10671579283) (lf 765699907515662356) (lf 10671579283) (lf 10671579283)) (lf 99135754527527676485877828) (lf 9224444023324234301610) (lf 116559507521576)) (node (node (lf 128104447402121) (lf 1062952876890751036) (lf 128104447402121) (lf 128104447402121)) (lf 132506252353743) (lf 68727597867109) (lf 9371954879332323426328)) (node (node (lf 7583703081) (lf 103365904662576) (lf 7583703081) (lf 7583703081)) (lf 16711884953) (lf 1139548161054703804) (lf 123159530176596)))) (node (node (node (node (lf 4630585349) (lf 14966423564) (lf 4630585349) (lf 4630585349)) (node (lf 12819308711) (lf 134153036005436) (lf 12819308711) (lf 12819308711)) (lf 6510321749) (lf 3375385)) (node (node (lf 1204243) (lf 6789140486433576091660) (lf 1204243) (lf 1204243)) (lf 1581121) (lf 16040927463) (lf 3457393)) (node (node (lf 123708011454623) (lf 130851816718356) (lf 123708011454623) (lf 123708011454623)) (lf 1053955576194228362) (lf 139104127393965) (lf 131954818023496)) (node (node (lf 24741897609229) (lf 6789167521225479897124) (lf 24741897609229) (lf 24741897609229)) (lf 8117540287063797563540) (lf 17114800375) (lf 9298059819944828796958))) (node (node (node (lf 11208302727) (lf 720652915320127496) (lf 11208302727) (lf 11208302727)) (lf 12953526425) (lf 778319) (lf 3162419)) (node (node (lf 1237015) (lf 96766418878476) (lf 1237015) (lf 1237015)) (lf 869299194305118384) (lf 108807751488355205487591464) (lf 3416479)) (node (node (lf 11342766215) (lf 1098969579281874982) (lf 11342766215) (lf 11342766215)) (lf 8707854109071898132676) (lf 1144046262788374758) (lf 139654889193596)) (node (node (lf 97318390292621) (lf 104464611000356) (lf 97318390292621) (lf 97318390292621)) (lf 2023635) (lf 1121531563521933528) (lf 139649252048936))) (node (node (node (lf 900803497552822404) (lf 8560027915313891016712) (lf 900803497552822404) (lf 900803497552822404)) (lf 16845889715) (lf 1013431976714698912) (lf 3424585)) (node (node (lf 10330573028832560988168) (lf 9003074034455920082956) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1026937276696404100) (lf 9150666052579047833768) (lf 116558433779736)) (node (node (lf 57728185999397) (lf 1098975076840013872) (lf 57728185999397) (lf 57728185999397)) (lf 44535523156041) (lf 8892402629997261095088) (lf 109961363914776)) (node (node (lf 7449485327) (lf 103365502009386) (lf 7449485327) (lf 7449485327)) (lf 8120901705) (lf 2089211) (lf 138551351017536))) (node (node (node (lf 5167751181) (lf 81373255860236) (lf 5167751181) (lf 5167751181)) (lf 139101174472877) (lf 7852630117) (lf 3408225)) (node (node (lf 1269899) (lf 882793497827508244) (lf 1269899) (lf 1269899)) (lf 128107132035271) (lf 62129722466349) (lf 1572928)) (node (node (lf 101716168319113) (lf 1044942876427747396) (lf 101716168319113) (lf 101716168319113)) (lf 1080978823360118984) (lf 139104933028083) (lf 7822176178857304195102)) (node (node (lf 106114751766697) (lf 107763951239216) (lf 106114751766697) (lf 106114751766697)) (lf 1007699) (lf 1139544861982818492) (lf 139652204838996)))) (node (node (node (node (lf 11074084997) (lf 122607358967856) (lf 11074084997) (lf 11074084997)) (node (lf 855785096216887446) (lf 134156257230956) (lf 855785096216887446) (lf 855785096216887446)) (lf 8389369941) (lf 3522841)) (node (node (lf 12013707411) (lf 8707601870102859120652) (lf 12013707411) (lf 12013707411)) (lf 1441187619047702584) (lf 16040911015) (lf 3195253)) (node (node (lf 1008911880453079192) (lf 792723705108496420) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 59928551661581) (lf 9298226494919463764140) (lf 131955086458956)) (node (node (lf 59926403964941) (lf 6936768495413189017636) (lf 59926403964941) (lf 59926403964941)) (lf 974937) (lf 17114783975) (lf 9298113863140357341214))) (node (node (node (lf 11208417415) (lf 738678308946083848) (lf 11208417415) (lf 11208417415)) (lf 16711622809) (lf 1827023) (lf 3350935)) (node (node (lf 10268893319) (lf 7231970430594467725324) (lf 10268893319) (lf 10268893319)) (lf 1613893) (lf 136904835915977) (lf 3539325)) (node (node (lf 1384489) (lf 828755800662409258) (lf 1384489) (lf 1384489)) (lf 100949364644900102929465414) (lf 1974385) (lf 7379409281792660979736)) (node (node (lf 130303739125901) (lf 134151425392676) (lf 130303739125901) (lf 130303739125901)) (lf 2023623) (lf 1121531562716496056) (lf 9298167911833444024360))) (node (node (node (lf 900812294652502148) (lf 8560036922513145774088) (lf 900812294652502148) (lf 900812294652502148)) (lf 1126004373065187482) (lf 1594336947366314084) (lf 3457359)) (node (node (lf 119307280490633) (lf 738678309348737038) (lf 119307280490633) (lf 119307280490633)) (lf 15503794375) (lf 16040960235) (lf 139648178307096)) (node (node (lf 57728185999369) (lf 882806692772347960) (lf 57728185999369) (lf 57728185999369)) (lf 62128917192783) (lf 7852679219) (lf 136349643374616)) (node (node (lf 7449600043) (lf 129753781469226) (lf 7449600043) (lf 7449600043)) (lf 14564368585) (lf 68727329366077) (lf 131954818023496))) (node (node (node (lf 112161729912970) (lf 792721504743063564) (lf 112161729912970) (lf 112161729912970)) (lf 8523358271) (lf 16443580645) (lf 3514795)) (node (node (lf 1279072875734843412) (lf 90169885884436) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 128107132035209) (lf 139104396091627) (lf 1736788)) (node (node (lf 8560118005452542083208) (lf 13959954512) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 942163) (lf 136905641205973) (lf 94568603549726)) (node (node (lf 105564995944616) (lf 134152230699056) (lf 105564995944616) (lf 105564995944616)) (lf 1827037) (lf 14093884496544365527102) (lf 139653010145376))))))
set_option maxRecDepth 524288 in
private def p16305 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x297a1c6c37d07190b2e1ca82c90596146a3e3c0870f8d2c5e21e811b08a929ce21d8a72962b0ea42d7439987c20e62589c5bf09360f12588c5970b752c3e20d80ed0c5f10ec3174b0b81720352334c67f0cd1196e361865a81b310e42c78b0a81a303641d080d0961b10b4572c43d022a2b92585c5270a8e1804554869496130fec1f880fe87330e041cc42c987020b2234bc6990d2d29e61d98a78960f10cc28785ec960b166425d85b6960710cc2f64b0185960e5257fc1ed04fe0a8a1ccc57d07312b5e1e78ad695fb029c07f4a75887629d257dc58f0b8a09fc54b4af98d6a190a12ec43904b918761ed861c95ef2b842d64a9788722a5a530c28d08822982575c37d014e2baa57ac443019203cc0884af3861e1052574c44115d12bc62bc846c95a710d420c85c515a5187606a861d0b590886142843d14c1087e10f83c30441189e313867f0d792bbe21080a701722a3212ec25d02092bb62d08adb88822b6a575c571071d2ba61488a6094e7041453982a295cf10f4572c3e908a92b8e53882a0953f110c54f4ae1896e1a9a547c58f151d2b7e1be82c10715192e21e837507ca1142324c64b0c912b76364865f8d32197a56dc5cb0c052b662168ac095af029c06a4ad587a6106c22345458a4a1512569c5fd1556111a568c3d7095216ba54ac43905062a52567c49d09a92b36215837308a12b061398ac095970ecc0864ac989fe173c2f64a8b890604b2533c0ff14ce2a2a086c443050e04321ccc43107312ad620d8a9a8c53190432386c30cfe18a433e8ab50209293e1c08a4e8c5f2a6c05c8681020a192c3174413882617c2563c41b07aa2a6c06a8679158b1aac30d4ac38b3216542364a7594ea0412560c5d10be10a7e13f829e87e7190432386c30cfe18a433e810507e6111a538ca710d810a7e21c841b053d2afe01180ad001a020251bc381146d2af63168aaf05412aee1c0839885930b241ca4a9384f62a4a55cc381072929ae33f867c8a97137c2a58a54853f0f5414f84468c3303fc30bc6230c310b8607680b914d60412063c61701a9017e06382e10789017602e800300bd2ade21685f0956b0e842234ab383e20a8a312c0a706fa1892558c43915612a2e21c8a8a9563111c33a86c3151718a43608a8a95070fbc541462b884e18aa54cc43d15312a361e7837d15190a7e14f867d155f19fc3234aad87d613242df4aab8cea2aa636186c0954f1744552c4330a1e17ca551c26b14d92a8633a8068953f0a3c064810c8c570a043154a9d84fe0a7a54dc3d5088d2a661f0842908a92a5e2fe86c10d86190414f4a958a4e17fa542c43d15092a4e0f882a08d6b1adc35a46658d561992548c42106fa0f241c784b900d12a3e21c85c514da17f435a86b70d892a361c780d50cc7198c35b86188c5710e42e28a6d0d6a1adc31586c5151704141d485fc9513175c2cb828988820a243014a878cc61adc3154a8587ce29ea312c38f0cca1aac31280fe950703040724a818aee15ec2364a7f8cfe18b253ec59b0b75188e35b862294f710b422a4a79878616ea53bc67d0cfe1ab253ac29f14e718a4538c6c30c8129be06085a1044529b62e285e294d703fc534c62914cf1b0c3104a6587c216ea250c4a309420f12531c4eb0a6d29862eb8a5f8b42180a52ec21b14970f142518a4a94b7008c040461d8d5a19fc30e4a5980ce01e252bc47d09a5295623e851a810717ac242851e80ff01fc002808294a70fac1e24a51893a05b45224a4f88520e62526c59b07d6133c2de4a4b808204f2329c06d03110cd63398652864b0c9419a84149493008c05644fb8a8213ea2e0c389058913a601584e88b7316e41d885c0948f137c28c469f81ee03d40074637886617c2304c46b0a6d000630480008c3f1a7c358868a86670ccc16c432f88f60e241634323865e0c8c20a460d8d5e18da2fbc60d0c3d13ee26d849309f6117c34886af0d0517be2f784050bed1a8602083c48d271a4c35041c7804a071c0954a45807604f2318c6af0c611a1e016848f0261182e22f860b0d0d290e27084e3082904ee236800f027611b400785a31483032c1134a3f89ca062251ec02d091e0b5251dc02d1473123c16b4a3787c20e6a51ac3b3044d28ce016848f025d148627581888a3b14742318520943f1b0c3144095890e17b2049c0930012025250ec5650b0d1c463888a1f06c60d5c3934711943e1c5c1ad87108c8b191450e4a1f8e361c7c1ae870e8c8b287c2a08a2089b3163c2d782a30d521aac32244d789b2118426b4a31887a0e041ee83c490af052c0a08856945f10f41f3845486a310fc1a8430b80ce06dc03c40f18bb6176423640c381860444078800e860b0c2c1d7830489d30e4c24582d889cf13a4273841487db0fb407344cd87da03a225cc677096f1adc331445b8972116c25b4321861a0c821a6c3e506da0b741a68a2f06120c5424b84cd0a6d0e8e1d483a30bf928be21e836d06a30b741a8434d85ba10f41b6834c8c0b175c3024a2d887a0dc421584508a7b17442fa453b8a7a119c29d4a2b81ae185e31486c30c2d28a611f83ef01d109762fe825b8c5a19fc36540eb89da1052070c0eb07660382077c25d0826096a061c0c301de0442513c5050a2611b2512c5070a2a11b2086c0f3021901a621a83c9082e111a032c06500d21052511c0290265) (q (ReplayFast.packedGroup 6 0x4aa04ac4310b02025455c4bd19312067c4a5498d829a263253bc3d3095629dc2234bcf82e604aa5e6c065078201e25e5c48902592f2601180b2978f10c428485810bd91fa6044800e8f8b00a41ce44f3805200b41cb43f987f213d427987c487f31fa427b87cc867f0fe419f4bc581e604725e1cabb1572027c01580ac9783101420382608783008c01383968767018c04842898bae0a22087c0f3021d0c1e1d983c1060d199e2358586882f105c3334bbf88662ef628b85f280930124309c6130d192eee00d807a977314442f94bb78a4a18025c9c42b17252ed605388fc976703b45154bb18a2217ba5d7c46b0a352eb627c85e4974f2e9c5d78bad139a06b44514baf831a068c0d088a6975b06540cb88ac974f2e9c4cf8895033626525d3cba71126069c4cc4bab831a06940d089d4975306540cc89ea974f06440c788988163000c0584ba580522e8e2468132974312a406c40c78172031c5154b9f8b9a17ca17ec3f1088d0bde17e82f70789126624d849907892e0623f8b80973b06540d089d097370b041c64b998cd229b206ac3db0ce22b142d783a901a90c861608320837f06fc51f4b97830e11b25cac3cd0ae2107c57b4b9386e6115a22ac3e508a92cd61398b82816b2ac421683730a1e2cd455240af816a001c0574b9184e617525c7c27304722e0a5c6c0a708752e2e2c78a41850629025c4c20f0b112e1e1f38a7d847229f25c2c06d001d2e0e14282b6970311f42f74b7f880611425bec6070bdd2dee033818896f30dac1a746078aa216e2301c02105b1175611a81fd056d174e253854687870f0c08844978c06181c58885bf0baa174c24b847f08d92dde276807303112dd6012813296e7163c2d64b71890a137c23644cf899e16fa4f2c15113c927de4fb8389120d2dbe55d8ab90bda02ac5b1c48705a92b8607681048cb30b9c1e24321883a0c8432c838a87572b842d442f18ce218b41d585af05e202dc1158b6296db00f41734b6b89160b4a5b4ca6b088d2d9e287850905a92d96031807896c701140744b61818203a25afc2dd06952b5631186b515a92d7607680fe96b7009c24582d696b30fbc26582450b7d2d5e26582450b71199e333838e96ab169c4b14385841e0e125a9c4c708d92d461f7824501cd2d3e24782d8969b0f0c0744b4b89be146a34dc3dd0d352d261f2837508b128be2158a2e968f132c2dc465f8cbe1b243004af795ee0e3a5a2c6690bc12b7619f8add086d2d0e207833c9683133c26382d49673163c59c4b3f85262cf62eb86029677171421b4b398a4a10da59bc2bf066d2cd6207833b066e009c16b4b33885a1142598c02300f12cbe33180d0965b0fe421b4b2b87f617f2594c5c5164f163c21b4b25801a02b2273c58f0bf90d262738349062d2b4e2c78ad28cdf14ac258866f0d152c8e242851881970c4420a40c581960312590c3e708a12c7e1418b0e963b03cc08844b9882e15c403484b90715199e25b8677088d196632c8666963717142fe4ad59612178a355c3eb099e1aac1834ac78d72178a551c48b05a92a0e187834a8b1710b422b45858b1611942c2453989ce14e2520ca2b14fe1b2c42bc5270c011b0e24082d48d6f04dc52046b188520f7422846af805a123c099430d861a0cfa355c3bf0b791aa601582d48d3710a422a4699803a00841cb468f819600e41e24685859a2ae2062c0c5001d0b2e1c082ca887710d456343f3886a0fca170c43b05c1189621086248c5310d431440c38886030a315c26b0c551a0e2138aa28ce710d456a405f8886017a2ffc14910ad041e21d8106889710d4225438f86fa0e3a1c5c37d0715112621a84488bfb10e42fe4109887604222fdc4390bfd10de21c85fa868710dc1a1433f886e0cfa1a0c437068119be358866e8c9f1ac432746598d3219621d5c6ab075519c635586a88ac31adc2b0466d8d6e19b21fec6c307f918d636186348c7f18fc34746558c7e1952309c6730c25117e357845e80031abc00045618d36158222fc68308bd19be342845e87fb19bc1fe466d8ce20ff21d5c66d0755041621d810485930f7c21782c88c0310e430046ad88621ab21cac3ef072929ee11f8a82949b110453d432f80320cba50ec23d149918162468a1c8acf110430243858706159a050c3850141115e21e845688ab10f422a4453887a114a228c43d08a10e761c0839c872f0e041cb439b87020e6a22cc43d08b10d3e21f834e869710fc1a54353887e0d4a514c0c11451043e221810e8c07110430146078882181a1b8c3e506e12bd61478af495db0a345764a2d87ca28b2580c3eb099216f2088c44302212b3616f83c48163002c0584a9b87d613242db46bd88d2134a356c3810b022c0214ac5cb052919fe21f82dd078919f614780c904450dc621e842b06e2114a334c6690d79186e21e8acc81af10d454d867d0cf219fc35586ad0c36035a55ac43515692bae1ed842715d5035e1ed8233008e12bc06b4447886a111a58cc30f08560da419b4b15822a2a7a353c6a70b5128ae21d80b902090f661ec804714552abe32082a08caf173c2e6846c8c5b1aac32b44ff8a1213fa14ec62d155e0a7206bcb1501ad13fe27f846c956310b432546c18d8610e436085fc8d4710f453d46398d4618e253bca770b5d297e55883a1073e09721cac59b047e16fa14ac443052a) (ReplayFast.packedGroup 6 0x268c44f81a71365172e2508658892f172c55b409d813a02b21c1c381070616221d2c27f10ad0d0e148849686830d0c1a083a5165930ee0098471063e30e617682c297cb06ec5f24bcd89ca194a553c0a7018d00de01b816b0279111e20d844692eb087c234859d12e90b8605382e082130a045548a1f02111a162bf83e10d0903d61398aa6814303d405043858b3a0e125cdc3cb17350bc61eb82f096df0e045e64a5f88622dba20cc41914bd30de2be82c8938b0f842be8a7c893f0a0c29389c48747127c5314109820e04241fd83a28d831b0432049c58cea0fce50f8aa90bf618041fd89c485fb0a04320864707e62aa453582fd074522660d58898986b16642df4bbd8ba22ef2619c7c703010b365d182cd026504ee107813a8d3b1a742b945e589ea1792618c48b066d30be26185b8985b08ac1114c2b833627420f4c1e905412de60268c0087db0e0c2c340a1841a0282027c04f07d9216e187834e8beb145c2fa4533861e2de21b5c381087e0c3c1b5853310b52bce21f8af2859f0b3c1cb4c298c9e1a2a53bc23314ed293e09381d090b7216c52743ab87560e3a06cc1ef01b1197e17183c4861b149432f830c969b0ec45a64081814e0e3a032c06501012aee55d839d07be28f2243c48705b11ea63aa82330f510b5e01582d6984f18a4150444b86ce112a551c39715462aea5b4cb690c8d3096014812a984708bc118874a89b3190c3118b0883eb07d425584d8984315a41814c1f8af20e12559c27d1565301605c8c04983b03ec4484c1b8506041a60cc487090a2ae2313c42704da13e421286270bc9305e2918b288d3b117c34e4425884a01dc08042cd859a0e7260ac3c100f52af655e810498270f4c6044c1195d21c22607c1f10e0530361b4845298170b3442f4c098832111a603c27d020d3016076827d02092b362d18acc9807121c1694c01818208ec073441d8182014c11d83ec85df0f5c20e82c10716169c1774bff86de1ac2276c4ed062d293e078841486070f7452742dd87ca0b741b6830297fb0f741e08bec8b5b08c41ed858f050216b25fdc18d1369134623e84d08f7b07b40f887bc97f3160428485f497ef12a41b1854695ef0f3457b4bf58182089a5a7c02d169d2fce01481309457121453845ad8b5a1a9450f8aa9165628aa5f8c02917c92fbe2d1859d14492fb61ee8a4f15460e4a4bac13d007e088a154c2a912e92ebe2328bae8277083409d4beb8a7e12ac0ae46c385f61b0a5f4c48f14452f9e231846b0b0500d601a805492c7258c47d80cf10992ea62b28ba897cb122409943f18b1e0a0c1f84185830a098251ac48d0261276e4eb89d1034226721b0c3610df122d60fd82b68a07140c23645b1876228d2211c8b513b50c6e35a84b708460f342b8838b063616c25d4c48d0b0529ce1a7835305ba0dea3d9c2330f650c6e18d85e08ccf118c333471786c21c5a165c3df05950fc61f885fc81c71a64071483183e2163c293827f1061279e00180050119136614089e70742136252bcaf9054927b62d182e31461279e2c78281054629cc32083fb0d8127764d18b5d139d22d64e985a713b921c652b847d09f902ee45a838910e1028605d80a092072f2c096848d0bd9218e060886301d11c964f389ed0712240a336c36506b61c922d8c37d083a19b22d5c5ab073e16c25cdc41d173529c62728a7096bb06345d444b9879212e22b0c41b16b90dfe1bf85608c5703b431542d789160b5a5efc42b17bd2f3e00f8bce96230f9c588410d817a04321c9c3dd07252f6e1f48bda97c710b459046ad87be1ab252fc5c50502297a5a9cabd020d264608c869a821b044c0864349882a01bc1a448638762089242fc3dd08522ae22ffc173025d05660ac88630bfe26440a8885e860f0c1c26649c587520412092c12517aa06bc08549a18ba217ca431c15910c626840a289c4905f05d44174b4587c20e5a538c1b90a35205e20f8b45071d0e4e214839685af0e4c16b47c789822d4a312c3cf0c49125e1f38597092d1b8621f84430f8e1b82317c0ed17c50fc61f883fb0c5d0cce01384870665157e2af8816837f019c0df42178816102410b825e90630a8c5388600905f120c012812e8abf06b4415417b890605ec00f812e89fb119c28d40998abe026410544db89b613f2416c49d08d9209e01b813c904b00dc411c49d0279052e412814b1046054c417414b829605044134825904a20c40a3882c97c7171452f4135806604d2047c063011d18ce31f863293d3127c52249b187de16fa4c6c4e50372194a461c3e1086215f455c45338a660b8c1a5485b885e0c3c1b5850b059a0cda27dc47109f52156456899f036227aa263c4c70b79214e27284890376146a3d5c1b9178105763d984a90f5505660ac815302960574429415990aa05640a3885a916322c446189ee90ab263442a48c3934a06b445b48b1916226d40d188c8916306840d388a0913b22744d888c3034627a244ecbe31162068444e4be3835a069c4d0405b803a016a5f0cbe1133a22ac0d689d697c32f740cd819511412f765ee89b497ab2f845ea88a7033222625eac19f17a92f8646289b3032e2752085c10b033606b44cd410b9152065444f406b821601ac0464bdf86d211425eec8c9032e275a5edc1190d452f66246812c97af21f40ca887897ab06c44cc4bd3804a))) (q (q (ReplayFast.packedGroup 6 0x2d3c3b385a508de066c0098b2d12d212243098029174a04bc4b8813f02c205d423d89310c6625b2309c46f0336004c596804518ae062c47a8b5512ba038436a401388de1d9c1cd8b4f18ae062c024801309122e6c3098c450b71184e24485eb0a3e11ae23585888027067c2d28b4f002601140c589790eca12345cd8c4517b2258c4c08c5b027e058423a8935092a00cc25a861300951d960cf88fb169e25e462a89868093062c024446f87362d3c62b818b0eca01265d28a2308de1224024476591ee21c41cd8b4f12861d9c2d2801318ae062c4778765185231544a44765969e250c4a3876508f231145ec813f02c22d0247bc87118ae062c0b882ad03fd21c61cd8b4f128621c44a4847b165a12243b385a518ae062c47b8029025e04fc0b0817512562514319c49505da18ca47bc95f128121c64a0818b12c91d9e1cd8c5703162f4447b8767128221c44a48965974a257a438c8f70316315c1cd8bd10ece25042448871127e05c45f9895f81f623ba438c18b18ae2f4447b8871128a169c3904767969e250c4388945091201145118b9b131623bc070893f12920e2406785a70ecd23de0c58c5717a221c4244839b169e01140cd8be712ca25a44bd897714462e6c47b80e112be033c2d386da96ab05c45e5498b8912262a4b2c18b18ae2f44244839b14462592319c1350c6612d24b2c96511f921c62a8817510e125960cd8489008a31544b88b9b01c2259436ac0cf00ee1b523b2c04501c2251c4778949127e250c067831f07121d92024c18b188a004c0148b55025604fc0b08b41033e260462d8935092a00cc02484b49683251c4a28943125630ec176849518190e6e1cd8b4117a22f9e246818b1316252c0cd89729683123462b818b07c204b462281710b3616fa4c5c5eb17ce147a1cdcc570316262c5f48b2d0e420f845f8839b146600b45a08c5d82e216e25f4c98b17d21c8262dc98105da25e25f4cc5703160f845f4843103162f44244851d1736181a5f4cabb17d22ae24c5cc5713162d560c58c5b16a925b64a2819b12d9257649f819b12b92d560148a2309061224095817116a9316e014818b033e25245118483025625140b88c589317315c0c5898b17a131662d3893e96ab261c5aa8980965b2cb44a3819b12dd2cb60d9819f1281262e596817102ea259e4c589850b4e259a596c4890b4a04bc51987c5073610c41ef851d165a154c4be898512fe0bb418e870e8e4301dc3904c29891217ac5ec851d0a3e04fc29f846b17ce16242d284cb070e30a44a24c5798a622444ac8191129530a623a82ed058a30a422d4c5587121bfa629c18b00fd31460c5895500fe313a4aac9550356067c49d4955928e06444aa4c4f90fe22340c9887c989b01d40e84c2781da09ac20d8c2696ff045434d43f385020fca1f2c3e506da2dfc5af44cf87d6166c11e84ce8f8b00b43e24bb984ee2ee2625c123024202f458e449b87020f8411c83c5044e16fc24d84cb14892af611b85a1044d17f60768abd05420ea432086431552188c58485fc975b109c1368bac9893029c1c6432388620e041cc857d118617b4015832316c52cf61408b0e958f15c420b45978b2e2cf2040c42101011a1e33283fb158d0a9613582a48a7710c420a441981da10621ebc4330a2e2f52190c3d70ae20c82184c3eb06110d161a2853a8b0712345f980ef178215943438582988f12345f94c3988ea30e2618c58f0c012ace2938c3115652d7620f8571151d037634d80dd06052cbe2cd823f07de0e542dd847f17112a561418a9504b62b82266c05309992a5e11680a7008e2cba53ac0a30605294e03780909367067c4ca42f98e0a26cc37f403985f200e417349b38ae21c1a4cfc28101da17141358a97075229d2269c4d509a6166c529499993322eac5ae89cc9333267c4d981931331285e50b85a7142131160ba8a8a830b1a7c0c24473802a11cc1768389058a303661484b4973705c45cd41c183822f3a53dc2390b36088a514c42b18191796213826d0bc9007653d8a29003a02ca621c2850571310608e82b8884b09b42124c3f8166039a61ec27711692b4e1e98ad296d32da41504c3187e619020fac22f03e9032e065846c90b70da442d4ba183e22e82595c231106118a62cb8b3e85fb190417e862915520e7c5954c2f942a26d40cc89d6816b0dcc287842d0be617bc05a840f186130862168beb8a222f562e882750be52abe03b88c895470a041f98aae8a17142c23647138d322a8a377c4290d322fb236bc47d0b71135e36b86ef008e1c4a169c2fb05a5084e26b847f04261594269849907be161a28dc18b0a35297610c8a5c973707040964b458012001402c410b97aa042c0d9819d11252b9e08c8ae6965f2cbc5cd4b2d8aa2135a0a8c14502a2271a3efc3eb07ce0dea1adc31506a50c361ad830c841718c4306813508ba082a0aecbeb02ba12bc3ef40e387c602ac0714af188622f1c57885ec8cb3001404841a1834219621e1c34907851b062e2828101da09ac55e82a107521b021a0c65b15520d0244cc41f04d60b8242bc0a3184113862cc859508da2a0461742e589ca1384130408d86960d3c172808c90ab0fbc2dd45838b122d142c141a190ae21540d081a31189215642b88b3035a215242bc1af0362069445646598cb2215c44a81b310a9215e0d488988cb3) (ReplayFast.packedGroup 6 0x7044a9400180920afc00a819f032618440c5800105d20bb41758023002200c401981c70256007c41b403382e205dc4224031923e20fc156817c804700c448f8879107e008c03c8b65168a237c0ed82c4806300a45d2803110fe21144a8807f00f20cac004800d00ae02cc06f8ab880632e9401481c1106e212403f80790656003405980ad07c62ae2008c00105da012400a81930c220044476883d038223c2008c61112520004176804908f20afc00a819f032613c40c5803300220e24018887f108a25340e385a7027e0594628892d063212541978651066a1a4c346857509ea12c2018c011094e070441b88470b4e00c42dc87f280630e74217807e80331d7c51b87588023255c0e0884e8003012400a819f032618440008011123e071c43f40118002012400a8307033e062c0e38011110a0a9c0ff401183b2077c0ee887b111e27a44354001802a067c308818b0002004400b8019058a00c443c8b6503b6237a018c019058a067c0b981db029900660cf8193123e21140b2817903b624b2000c015033e064c308818b00c6117424a8001123e21fc496802502c605945d1894d00fa2112000c063092a117400a819f0c22062c162800102e20584497887b004a2e8c00c89368003184400a8193033e018c04c8495058a00c4030813f08f2062c43c891b02d2183c00082c3063201fa000c64d0caa000430a8097009603340678a4911d9026604c8929092a062c0b0887b026a238204cc49508ba062c48f887f02f224b4012814d02c62e8c4a6807d8032255a031c13f08f200540cf81930c22062c166809900c6247c43f8179125a00940a68163174625344ab85a708e612d430988f080c70b3404c813f08f200540cf818b060e0584164887b11c212d401280630d1601f4327863e860f184449442cd88f200540cf81930c22062c0ed82cd0d16193c1618319060e0c7c0b0807f10f10c7e03f887a860f00540c98958859b04fc23c818b096a0b3448f887f125a00940b18ba3129a169c4ab42cd92520b260b88161125e21ec2d38025174624da162c2c51082058441f42c582d605cc48d41798316247c43f88e5003e2d9204cc13f002a067c0c9861103b602640a6895902e624a20a6c18b107e20dc41d8135804a2d9204cc099026a1a2204cc479096613dc61c81350c99012600a819d12e500662d38479002e057c00c82c309f213dc2b9861f08b5006632883350d261a342b984f508b5005630884f103162474162893f002a17fc4a08025035224ec0b8812a802b0b1449f82cd128611e40248611123a13c40c58033003205dc0b881791086255449d8945002a313c19887668033252423c82e90256071c0968029003e21f424188ef10860c7c4a28389003219343068949059205344958211013224f2164c7ad05921eba162c2cd0092184448e818b04560b14095812d0052007c24188ef10860c1c4a2815f019e1d2a162c611123a13c40198611123a0b144a081a9127605d44a282cd02e6012411584f112921aac2ef85a70bde201a162c13f059a250c23c804905d2184448e84f103160b140198c45038205844a48945108624ac2d38495168212d4239887d06631a2c4778025091d0b16308891d059a250c23c804905d204fc278818b12aa24ec6278025174625245ba8483128a150c2d3845b0d16193c00c88ef058a210c0298c51059202ba00cc0190b810b36308891d03a7062c35740498c2224740c580490d5e250a024c4f10c2224740e982cd08ee04fc0b88175128a11c40b0892b092a210c17682bf127e062c01989490662169c0148049096a21f4309c68b091f193c1624477859a184448e818b08ee31144a244778c2224740c58c2503a6210c308891d031628cc4a182ed11de2f4c43e831f02562f644a483890fba1f6c21787c4866323bc421893f01c2033c3ab42cd8c222474278818b12aa313c012812b0316184448e84f112aa313c012893b1746252423b81d3108604fc1668a230906123c4a2894305da150c16283350d1a1d9c62c845a858b005c17682c518720e1c18c80b3001a296a166c18b0c2224742788955189e00940e9884311de00544a18a3d14720cc41664015802a04fc0c58611123a13c44aa8c4f004a24ec5d1894908ee184c19a86550d1a18543b3893f019e18c41768945109b120c5ba4767827e058c0bc892b128a125417685430965184e00a818b0c2224742788955189e00945d1894908ee17041768945090604ca0e9c611123a13c40c5801f0ece255449d8c4f109a059449581d30c2521360c5801f02551d9e308891d0ecb062c5e7417d82fa07fa36ac00900f118fe18c82c28c6705b45674631809600c4309cb6511c518460cc894a8c1f24840cc893e8067062c5ec8ba5091a2e8c5ba813f002200b400f861112aa184c622816102e218cc62d898112c624d424a80330096183c09ac631026918ce0cf88ef1286251449f892b05da30ec06780330caa18540254611827e062c4378c4f111a221c41b8c4502c205c423c888b10f6220417684950066033c02586110c2a193c31f82c309ee12ca2ffcb2d110621f40ce888c88df154452a401388de004c62b818b0bfe2f3c309c84d033e210a2ffc01318ae062c2448851003e17fa009c01308df252c0cb892887370e6c48e81ad12810e6e0cd81971245004e62b818b0736)) (q (ReplayFast.packedGroup 6 0x10ca170c27f05c107a613481e88d4b07b461346a1827a209c0018c3e8d3b09ac3fa4693837e063a297c123153d0d06297835f0681111e33b84468d1b171458d843703c607544e3468b88c22e242dc431988360c62344c3b9163912d60f984b487ef175c1a443f587ee0fd21a4c0f308860a4c59f83490acd180629381f115450fd61fa8adc8bff086c10c80de8a53149c294880e8ae7001430a8bec84a309440398414876b13cc2ff8a3515750d1e01e83b5082a0d1c529432987260ca435841c9974e07243d342fb84d61d820cfc19f13a60bec0cb89aa8a1315cc3af86010fa901961f1838107820192131c5090a1e230c561802b15362d8a0c8c5d104c5056e0ad89ef185622da0adc19113ae069c455414f829e26b44d2815b10b1053e3448867029e2192344c15513c9063e4ed818f17f627ba0c7cb9d031e26922e6c9990b9a1a240c781a913351a264d1819d132917364cc8bab035e277225ec4bd08d90dae05c8aef010208ac33082b7143e0daa2bcc4310b9a15e42f8460f84e62682301c081150e2eca0c8c191031e23220c9c60303261a240c8860e8d13064c4ea81a71151064e0d481ab0326229a342c685015d14ee1c0853a8d0b195c57844e187de01f454084e110a90bb60058003016506961f1814c80f3069403c414d88621abc0a682ec873b10c41ce46698b3629e4113465d831a068c45546378cba269203cc63700f206c44d94079912a0664451400d8dc22062003c00d000e01e232ec9d1032e22da32ac8a1134a06444ce416782ce2a2a328ca7914f5060611a81808bbf262415889fc851b0a342ef46098ad22c0a154c285055117d623486088867174421985f48c9f1de414187c085530aa413882b88c9b06e428a85870aca03ba154c2a903ee2a7c57486478c8e1eda1efc3df1599191e1418774809f02fc02746418d3602ca122c24516a2038405e81208c7f0f9c5ef4637834a268c4e7819711650b8615086410c8e2aa453582e08c6306241e1cb7701ee10520cfc2fb033e06c44cb4349876e0f0a088c3490221090612087c70b7118be2138ad48a83217c354830289b7150426d461f80da024227ec46109f9008628b80208c2f04e41134615800a2c92309c4a1045118461f0847f0afe16da240c2390c2229f223fc48108fe2ae2308c47f0b7d131e2bf84c6890f07245d387cc85a7120416940218042121a307c18f1189180e301860f11460674456460f8366067c4e646039166273c0cd89ea834b06940d181ab0322266a0d2c1a5113e063445441a58326069444945ff947a311c55c41dd8bfe07721e5c3cb0cd21a0a300c22d0f6914de23084630a6d0f2e1e58ade868f10fc1da8347082917fe1b186f8817702ec45745e395562ca217ec28105f9105e1e484168bbf030455e45d9879e31222bac3dd0ddd112e219844a82df045c0b74081879e0202276c5d90ae901ce03984ec8b9710bc34243ab879a0eaa2e0c3e314bd112e1398bbc87a30f4422545758b3a307a2b9cc230f51156e2148bfc8a8710c45fc450d8b3212744d843858bb20e12167c42f059d140e4fb89fe828b219c0a289ac81071394041446b88c611aa1acc3590e4d13de23286bc896b09a415044b3810e301a258c0b9152912561f4811a891f163c19fc33f04b611da239ca2108e6286a23cc65d0d8e0b0a20bc0a7082d11de297827f0c0111ce1c48916821f312c087445d8a5e2ca222dc2730bdd116613f8b5c820f03b4083436b84f62b8219fc08718350a6633b8623171a0a6420d8afc866b0e4c5d2885e824b178c35a86a6821704940854331885a0cbe1f38b1686570f9c30d43238c322c2a18fc3d3158d0c66141862e860f291411342fb912e22940cc88ba85db10c455c42eb84e609c428e42e98a1a140a170cc09073e2c6a166c235057905ee0f8817a8593174419142c78a46021442d42c595a21a9455483a480ab1a3c34c805485870b6c1ae8525067e2c9a156c0811892099623d869c84170f9c0ffc59b099608f42df41dd84fe2e820edc1170d3507662ce820f0445071e11b8b6083830fcc550417d852e046a0bdcae30bf505e6140803282ef029c0b9c0af11f905c61b7845882df2b2c351416981da2e2a075c3e70c960dd42648aad085216e41df80ea82cb09f4019416388562b9a0a6c4f3174504d611880328257108457e40eb86020c24245860281bf1a842e540cf81da1892056c6b10606217c240802b0d860bec1b984d4813f03b42b08a69020902660758264812f05bc412407d8b3212ec2df40638ab62dc42ac40618c2e034a02bc5cd0c6e2eba025c273188501264e188e903b62732019c0ed079e2a9a018c42f06d5008e5e58bd90bdd007e08b8a9e80330dcc358401788420b8200ac11b0d350046046809280031844494800103a625f2000c015033e064c308818b009200040088929002e21fc4268952802f05c462281c71115004630889290022005c0228001009211e400a819f0326062c00f89531116009400c81c7027e0584499802312b600c40578abf015a0e1c18c8097058e082c3264031808a218a011c09f015a091c5a68bf48033062c0128ba31306258402282bf11f20384067838912ce006200fc015033e13c40c5801f188a313a00fc18b109900460008049002a067c0c9818b060e00444228837105e212a008c18b02f6) (ReplayFast.packedGroup 6 0x17c5e185690afe1a0c07886bf09421924113822b181e0a92031cb1501a203943fa844301920a3c57a820b00c6017426b827f10d1018e105859b04d60cac1f380eb06ea192c264822b080216dc566856900c61a0c0f38a5681cb1fd4068875f0fe103463148708816303cc221859b03ad014600586ff07c20e040798443052e166c0648a9f051e2bd41e28123007a08fc33e8227041a128452580b10afe03c41a38391048a039c02880de81970e042e5842f01e2032a05ecaf30bb603c4561865e80bf166c1f0838100be088a058c59b047a2992040c3e10702166c1e2823d099e2c4c17340798d061afc3248a9c80b70e642be84310702110c07985d100b617c42f682751486098c165405f845208f452e405b888603cc164400b80161c12019c4070825002e072803300b60e1c005838700bd002e5f183950a9e10b411f84e10b9e17cc2aa820b06563084005824b0dea01fc481807880bf082c597800a80b7039402f8033070e007614b859b16b2002c10681210039002e11f83ef00fa03042cd800a806700cc11580e500be2ba4210829701020cc402d80b10e7a0a043ad82fd038201a439382a28163029c02f8081052e0cc40b9405b8ec61744115879315de15a42cd823d1536016a040c0330456017c57480810ec61cf44cf8760810300cc115805f15d202040bc803301ca017c058823d0a721e4419586250f0e1dd42b48a9704b61e12058c0330456017c29c829f0f15020611581650f2500ce02f8387052e00cc198811f015e2ed4368405b8f6e099411687eb06922bba019c0e500be2ba405e813f0066016c20c8b3d05020afa02dc05b0e8e1ce413580d080b70a5c222811f00b608b43ba405b814e0e1c05788f280672ba4072805f017a04fc2cd803307ce0cac07585bb0ad2016c140862b0c061d8202dc42100b61d1c3a083cb0e7d016e04086650d721a0c3cb877b152e1e6a019c59b00b60a04019876d0e9a07b43604033913200cc11687be80b70a5c08f83870f421d143bc826b014e189411688f30ad202c4580879500b6011c423413f85b204fc3c9877305321d3c13e86a485b3166c1f3832b01d6202c2dd826b0ad20b64067876285b31d243be879d152e1e6209fc4210f821e8c408876f045a03b413580a7079e0c8a05ecae9017a1c2413f813f08322cf415fc2fb09b104fe1c380af00be0a5c222811f0e7a017c29c80690cee12dc311867515520394265813f0a7e108405384170bb22c2447c879108f617ec249856d0cdd02f602f80e504161e2c1db875a80bf039402f823f017a0fbc03e859b060d0ab60d8888280a301443f440d183da0b8202fc05f0da1018e2ac806313d2083c114405f81ca1ebc574805f070e02bc05386ee80bf166c064820b15ea029c19583e7070e0afc2b480810cd617dc15680eb06ea192c264822b0802034402f867f008a0c14245865905b10afe105832b04b60ab63f582658fca2a5c3db425b814e0cac1f3842101d60dd4264822b0b6e0efc1848301008a0afc30480d083cb08f45a3417d814e2432072c7030d0e039457481e50e12149c0f8817d17c60d5437183f3072a1a542e9417d82fa2a120f2c68701ca2f8c57487090a4e09fc1478af5068a28620ebc6c315e903960728702821f075c1f940e58d0e17745748421052e0ab41f7810f03e21c2413f852703ca01a433a8681155219241d285fb0546164c2c885c904560304072826483cb149c13f81f107de0a5c3c580ed04b62acc30083f30456099c13486210cc21a543e4859b01820794072c0a3024203920f2c421071e03f41c685690b7a10cc25387e7063a151a0c1c59f1521043e3438421052e174407981f1182209fc2938701079201a45b486750d02099c31a8aa90c920e94151858d04560a3c33e82610306094c08781e4855b2ba43d782ad0eb61d8c29381c10e790ab63d786870bba2ba421080a70f8e0ab40348675155209fc29383a50bf6164c2c885c904c90ab657487c7079e1084293878b01721a841f982ac8f8f1ffc14c87928f8b292c11247af852e14ba3d6c2690f9517f614085fc8f530da4541468795d21c1c384875f0e05189621086250d0e0202132c0690cee12dc1e48a9104ca0e323b9c77310220a643d2439f840a256212dc28107420e7c082825b0749136600b876082f707c413f817b09b20a823b3cb99071d0ab654a85930b221984156475f8b8a09ac0bd475784d6202a294c52910050ab62e482ac8ddf0a3c37747278cea075c08446ef84fe243a0bdc52704fe05ea370c27517611b1e13486f48cc709f44a746098cc617621a1c23f06850bde17b80de8b3f15a409e453984d61e421dbc0ed014e10841db80ff0d8e18821dbc26b0ff90a6605c80ed161e0a6455a4173870e047c0b943498a1e1822163caa3058e2d4a087c085021d0a4e07985d1085a10f41498adb0692159c1d883b70b3e2f7c29c46c7943e3012361c347078913be18a84ee8957046415c40d98956036205fc0bf01d110460c3882c86f329cc1bc41d595a60754594440f881e104412f44258d6a188c21283fb17591af6201840f0be116562dc85950b111a860768a40812f089404b8394827b08fc2cd885480170894350800b0279091602982448d57163c53b450b84ce14f2280c5010a150c1e5ac8af5051e0c1a350c3ef00fa2d6435046a784ea)))) (q (q (ReplayFast.packedGroup 6 0x148c26f850b154502661408bb7061a1b2c1d38a7f0209017e60880590016019403980790dc607d437c86ed01321bf402f81dd0df5017e1ee80c10702012427685d1085210f402f836915e60c3c513869f066e0cec5bc82d70d4e2dba04cc00b00e6304437180ed091d020629285470d2a196c55482c280cb01e40328ab10e050196040870300f2174402c83dd08520e0421e8bff1842170437a86c7029a019404c809f80ee1bea04cc5d1119222842f588d903320944455408187ba01ee30d870280e72dfc02c406f972e098202cc09f00de1b4402c800b046220c421483f70e1101be037870280b328b400580ad052e0f7403c807300b201ec37180b10e1101ee14b83dd00f201cc02c806f00161d74418876280e7002c056807307ba01e414b808080e7002c214807900de01cc1c087030df21c2425480a108f203cc2e88af30df901ce36c86d300e60a5436f40738b1e0b12037c00b015a0a5c03c801507ba10a430d864b00f603245ff83dd0c3610a43258381087a03cc2e88c2115ea0a3c2768415178e1bd40a6806f013201cc18b846709c6067c10a8b6d078901ee1ee8429078201ec30a855a81bb11c426d40d58b361202041c1bd0105017e1f1805e81a319cc00540cb8b36126a063c5b50425015e02b85ee817b0d5c190407980f21a6a054c42907ba07440e58067182901e63838c1100f202a408a86e28163002c1ed80ed0b5a0a042b48a75018d02a6383800b015202b611886d081532ba4005826b15f61c2204cc0990b46184a050c67101aa215c2d5409d8d5e0cd2040c61b0526016203ec0e7083a1c4a03cc26b084e03b4140862b0b8a15a418180a314cd016e05480a080b3046c52640518a62061c2774049887e168c32f400b80161c1201ec4c5097900e61938a14803b160429e400b801600f400e843d07ce012419580510dfe0e0421486b10c960dbc02c859b03fe030411f839505ee08941da8a3100fa155409182270072000c004807b04a6091c0a781c880b32d5c1f38b05015a03742dc405186560f9c14b80150662016c2cd81ff00a203ac2dd856900f20a0402c40798e861e7c3bb8683045a2be457f405180a21e2202dc29707ce0cc400a805b0d3a07fc574876b0f7609f460281ed045a0a7202dc297002a1e2202cc62b0ed21ee440680b9176608b41ec40518456267c3fa4049803a00f402d805100f2020402485690c5615f43834049868620142be83430e6e01442be843d06861d5c2bf85690b360304518823f08520e041f3829700b21f14525822704ae09541298247040a07c41a3804880b310a41c083e703e209f415086430c5e028c600841d0d320162040c59b00b6007403c80c1146208fc214838107ce10f4181885f0b7a02ac23f82f309320b5405884d480a31e342cd842907020f9c04f80c1047e28c4028813d0afa15fc29c83430f4a05ec051839301ce1a6417a8059817a15d2028c59b013e0304518843d047e10a41c083e7013a15a402880a30726039c34c868f05ea15d402c83e7087a2f7c04040bd87ce166c21e823f0182039c34780a10d3e003c05e831301be10541128257044d014613580510c8605ec13587931526165a04ec26b013e0c0c04e80a302f61baa058c23f0182166c1c280cb0d3e1adc09b82550449027e14b8014813303c404c846c813b03745884079803a016c01e829708520cba02dc00b0dfd007604f805b003a0f84218857d0732230c5648b050056166c09e807915362d9c342401d80b6002c01e801d0f121fbc57480b080b7027c01e800b0dfe2ba4068809d01ca043c57483990146201414081090f5a016a087c41b0212043c14082fd096a1bd2087c41b0732028c3e782690ac2188c33b844907a20d943f28c370fd503963c6809d07322ba4051879302121dfc134817a813b0a5c574811f01ca02743ae8b3d100902762cd8399014615f421883e11786230c0158615018a043c04e841b15d20e043b184ed05020bf425a875104ea1a9c29e819116c6214c51281b9143a12fc566874b0b7a085c0a5410f81722c3c21d827b185903963c68ae90732230c0158615018a02742be843107c22f0c05183810f2613b40bd826704d214f40c8877f183206e43538a250d522b340f8881e81a31fe437f80d10f162ba41cc80a301ca04261f084310afa166c11f85bd08fe230c1cc84ed04ea1a9c29e86a9097e2892068c7f90732230c0158615018a02742be843107c22f0c14b811f0f162ba40848399118600ac2be843107c20e0427680d082130e6405180e58ffe1f2413481f30bf9034635382750a7a06445b18a250372287456687bd103d02c63fb8b3d0eb1027e01e870115d21b8c048c70908321c1a03cc3e10afe130c2db4063821e042202fc0ab059d016e2b0809f0c460e84223405184d618ba01ec00b007a016c37f403d801600f402840558702015201ec06308522b94031842900f2017c1958b210c960dbc2cd80c915ea28c401e85730121017e214838107ce110c14b859b01920a3c57a80b11462017c12c824f007a2f0c2bf80f113da128404883b3044e001411e8131040a121a03cc06308520e0406883e7088609ac072832b1642192c1b7859b01920a3c30880df0a82089c2b4822b00f1048e2148b2106de192c2d984bb05ce28c2072c0d100c6166c064828f08520e041f384430162) (q (ReplayFast.packedGroup 6 0x2d0a01fc03f09a5038650789af03622302016c7a9075e2f7a012c025005a0cf206fc28b056d034626f854d037218c42e885d70a6e1462067c1b5040102f627581b716f502c60e2807e810300ec30f407b86b21c7a032c21b078900d601a83650e2d00d638f83670e1d006e00d803480c70d8c38e405f832e2322028c0770e45005601c805f00c6033400a818b00ca02bc30a8b31119201dc02887010e121bec5f8850f0d6228b44da8703064e0da437c81a311861bf4040870480cb01ec032870080a3062c50a85ef03620142050c96f055a248a04cc8b9135206c4501403980be018c00a807b019a1c040c586b1013a26d403286151662232403b81b1032e00e437d8a1513ae217c1b984e5164501960c5809d136a1ac41c9803911920ca403f403980ee06c401c86fa80bf017c139807880bf018c0668015031609e402f86ff015e0f3c21080a71036207403287ff0ffa02843b387fb0ad20a1411c859b0cd216e453c865102ce0264127824b11fe24040cb8199031a21dc48a89070aa202c2032c18b04f21bfc0538421079e007c05e8b870ad2033c03240bd8dfe029c06680af0b0a0be448c40658f221d9c3c9405f802a1c040c58279003e1a6c35883dd055e0d54032859b170e1b8c2df856901da1c2425387070b8a017c31386bb0df61a5c195863f0e061bf427a854480cb062c13c83dd003e1b8c07687090e0e171431386fb0c362f7c0328702816705244c940b1864a147204bc2831195018e3808709002a01e40318bdb0da1018e36883e90232025c03189910dfe062c058853f07f214740c5807f0b0a1bec17c807711ad02c6383870302320fa45a481710df21bf438286fb00ee02f2031c11907d210ac30d83711452114c1aa870300ca1f8c3f68063100d01962e285e50d662aa43828b390df901465d289b4802b1bd402880150e1209c4059401580a202c400580650fa6002c00a87d10506005a00ac0cd02060052059c285016502c605887c901be0144058828501a21ffa06fc053016301e405886d0812f2a6404b40b181621bd206cc28301b1034613880b38506282a04bc2430182166c0e38b2f012d02c608c827112e50266124824d044501ee066809880a3014403c807b0e0101be078806e81331bfc057817c812309c45c1407b8dc6045c06681db02ee1bfa03cc00b0ded01ce2ce820f0cf9019600587d880c7163c292806305b60fd2031c58f087212a423c82db05e1014600580510f86018c3a9810d0f01018e028800b0f86018c086877e80c7002c3e1801f0e75017e2138a6c80a301443ad8053021a1e2a029c00b0fa501460058051162a1e0c142823704e212aa028c00b0eaa007c39e403d884e2a3a015c5a30c2d002e57480650056002c01e8b0f0dc500f613e827f0f2500de22181108057014c14b800b019a14ba005c00b0522014404c803d00a60a5c0908c0f0cc600f402982970242017c368823b0182002c14885a1044e04e4537820f041a01440488065040600dc0b0816d04ea038407480a307c61bfc5e480b3152200ac2b48a2509222e5c0e7400b8da2017c11d80510122174404c80ed0182019406886751552287c005841b007a014c13e810507520f4c14b8121181e13345b4895904ce080c5df837b12fe0d8438183a50fd5017e028803d00a60a5c0908c0f073d014603286d1018202640488073047600f402982970242133400580d10cea30441f98523143e09f4083808501da04141d385d10d02192433c862d0cee12dc20d83d300c612cc02f8b6905461bd437e86f904ce144429980510df601ec1b082ef0dfd01ce13e800b00f201ca048cae9013202440324099807a1b8a03dc0c10ba20e041f184ed0a860124236403d8da2304401e806480f308bc376403d801601e411780d10d02192433b86230cea2aa420d858f01e62bd414786ed04fe017c23b83a515a630c427386f50dfa1c0c38383fb0b86171c13a85110112022c0fc825f04c2083c1068187007a003c14d8127189a040201ec1f900f613ec01e89f080f707e428889f280f3002c1e9858f01a219e433885af0d02192433a8aa9051e01e411d827f00be0e945698c3109ce1bd438187070b8e144427d8a0680f309fc039c0d10d02192415181ed0dd90196029870080bf09fc0f440598b8a1792029c00b1822163c03280ed00b201e414086ff00e61b4403d805f0df6026437e81f50dda17e41d281f10a4e1b24365869714fe2fdc08386f9010a014a02fcc110016019402c807905021bfc03986d100f610841e6858f01da02c437a86c703e62a8c02f85250df902c637f842d0a2e1a9c2b483a5067e1b1437e84b706d20c3c59b838a80f70fa437f870300f62ac437d80b10df1014e029834c80cb30443718079161a002c0328b2b0da10196032870281030d74254808080cb019403c8ab10df1019603c80590dfe019437d80b185822ac421685d118421bd403f8077119e2dac058406580f2016437f85d1160e15a403286d08163300c2f640658842019400540ad944a2f52050c3cd0ae21d9a03cc707182209ac02c800b08b21bfa039c135001501960538231151a0ea457b405f85020b1a02cc07900b20f742148381087a002c03980650a7e13b40608c110b1e017c3568acd0dc611b451680ed03ea1bec376841d00a6026437e836d062a0b745af8c0f09d2) (ReplayFast.packedGroup 6 0xf5c15481e704e2174411c8237046a00741c084310b022f5453881c301de0984108840b018e008649c80dd028e24a200ec28501521744138864d0be62f040db80af00e5006e138801f0ba20a140048239046e2bb411a822b004215a41eb801b003a111421e842d02de30845ea8bef00660e041ee86b10af230540568085078a02dc00a86cf00ca00dc378406581f6191c46540378c3a163c37940338ad21bfc3a58aef0ee9007600d828504e20aec11b811d046a03f200dc28504e2007c1eb85d1001208dc11a801b087a10b46108bd517de00741c083dd0d6215e402a80ad010a0f1403280c509e6043407f81510165007600f8271050a006c2168bd518422bb428a8445004208e42ee823503160a5c2c3855d041e13dc07781bb002a09bc31e86390412269c4f181531401006e14282710576007c1eb8021047208dc2e88235023a2f142218af50192098412f81870aca0854108801b070210c400e8bb9006e053c06384a4803715943028587170214540ac801b03a1008611b8285003e174411a82710dc20aec0198ac10bde098412f842d086206ec108811d0dfe008407ec0590f6100862f780af0042016407e402181fe00842814045808a0052054c27115821eac2f7408585be0b8c1bb401f8152007c04240a9846a1bb409386e30e0e08ac11c8129010a088434d82b301521c242e280b9152a1c0a094c6ff05f22bba093c2370da102a611b843d046a0e041ee84290d62186c325836f00ba17fc11a827108521ac41da80a90a9e0562086c0ff10b2050443040ff90ca05444d240fd83de1caa042c70100b20212073c5e30ce5021611c823715d2021206fc80b0f222c7c3b0408581be1fec3c7808510262c7c3b840df8e021b8c33986751552035c40583f10db900260048005030903764c282b313f101be06180c10116166c2bf840b044e143403740a380d2028c1c083e301a6035e18c870881a7030422085a114960a32065c0c30116166c1ff8409081616f4113826108fe1042061c20f12e902960ae87b5100212b43f040a3888a016408e82711885025e0da85828117166c0bc4089823a0aea039c04512e501b619b81bf067101a637f806d15da09cc04485d10e120a14039823700d21c0c5528c3d0df61bd403f8077012d01a657680690e1101ce37f8059088a1b44053807280db1bfc04580890e0a1c1c60986790ce219dc33a80ed00da3042027c24307de0a142cd8b8f01820e5406a8c3d03ee089c24e882309aa0bb4027408b81161bfc02c8445050a166c11c8b8f009604741f7818301820e540518227093a039c0b6882681170224544870906321c1a044c0590dc5021618c880880e702bc08e88fc80db163c35a8aa907920df420d84350ae20c7c59484b90b8a29b42d480a5092611d41fe80dd09ba1a44306845f040e0dfa02cc03100f1011660e88fc8063043401884450a5d00c6530828b00621b4402c80f304e6174457a826100da01143708beb0ad210c40a5401d8862289400e846c808b1b44022844316ee28fc0c4853b0cce17ba02cc6d10062011455a86770c4619d455480c90516110c20d87030e121c142c786ab0dda08d401580f304e6174457a807304be0984042820d00da298c1a085270dfa10dc04583fb0186016407f80fd00ea02240fb8a25149d022637a8b77147e06cc29d80af1225016613985d104c2028c05386ff0a7605240378b76808b032414582390b36271411386ff04e6105c06f856916fa17bc2dc8a7d020a0fac319403b80762914411868a80631c1c384828701e61b4455a86790ce219dc25b867515520f54221841b01922bd4022870300b21c1456981d515d62ca422e86ff03c61bf401880890df6109437a80d316e608ac03980ca81a707ec22e86fd00622b4c59481e30a5614b40ea858f0ad215ac2b783850c1618ec10480cb0d1a08444f140cb83f609c4065802b00de0ba409484c503a22eec0c040cb87021bb411980d713821be41ef8a4480b308e42cd80cb044e1bfc01d817b082d01163688af5010a032414380f3156a19dc35a86751552110c02c852706821bd45948b3b0dfa09c4382858d0752022c044823914f6089c039820d001e01141c083e1026a0124263806e808b08e41388ab50cf22b141ea86ff015e029c5c680d3008a057c0fb802b024e05dc037415f8dda27a4411815f122105ee2b481e5104616e20bcc135044d05de2318c3282e70acc458417191aa22f42d388dc81f3285c50240dd84da304c33c86710cee1ad41e9841b086a15c418f85e10b5203e418d80dc829316040a440b5824202d20b3c121092d05963d381fd0f85053e1dd8346829b1f7c1a5414b882e1bfa0a4c2d10739045605381148287050c4db413f8c6e197432a4069893e01a209ec90513ea0e244fd41399392263c0aa885c81872e14061413587020f8452541318d621bfa095c00b014e1d52030c0ed01720182091c61b07620a22090cae9088a099c00a4061879e04ac0538060823f004c446411b817203b421080a70c322b5a08ac3cd0ae2107c3b341118e32011c36d40b1865a02c2032c21900c901ee03d872a821f2f1420a410989ca1744318410790e622fc1c488c680af15dc02b4105890a1b5a081c39b1105040617f805c808306c4464403f893a208c020803e81e3000c36a40eb83160622072c5f3080a))) (q (q (ReplayFast.packedGroup 6 0x9ec08885d50de1007600c8373065600f4005801d00f204c42e283db019a15c408a80a7102e09b4278804f011501e600c8706803b03741958079003a1cd203cc0dd00321cda00ec00b01ba007402787d8803b01e4005803d01ba0dcc38686f3026203b41368233003901e6005803d01ba0dcc090870d026203b40fe857106d61baa01ec07901ba10ac1958373003204840278ae70c36192c09886df0dba1b6c1e386d3083e15c42e2858f04da049401e84af04f6175436740ed822e2e4a06ec61b076210ac1b98123167e0372073c70704da039c05386d081cf242c071c5710e09022e3ea858f0fae1f543aa812b08422e541d58aeb0a12129c330808b1552305c2ab40e198a6010206fc48911610376228849508ad014e4b58889035a249201cc12101ba014c06e827304ce2ba401c40dd8016003437b40db83a60cf206cc483016e02d401740d78316291a019c18b006503560c580f081a7062c08440578316015a065c18b0a9503260c58a22813b062c04e40c7831628fa062c18b09f9030e0c58630800f062c00340c18316309205fc18b179902ee0c5846e8173062c5a540b78316311205ac18b16e902ce0c58b76815b062c5d740ab83161482054c18b07f1028e0c586528143062c0994097831604b204ac18b025d02460c58200811707e437a408983161472042c18b0a3d02060e886f480eb062c28c400980121bd4139807500ff008c458407d8dfe01ee03d807d034e06a446688d7071221d2011c00904e6008a03ec13d036602ea03dc725020e06ac4848a0d0712284a02ac0e100aa06bc0d9889a802b002437a826d002901be00488b10de901a60d781b3112d01960f5870280bf2784480838913b100c6153800900621bd202dc05b032a017a02dc9b503362282020c041136a22840d989bc8083016c0208a1480b706bc02d40638012004437a405b835a236202ac9b9035a2342008c0110141012e00486f50e060bac0f5800904e60fe42ef4049801a193a021c07b0cda010c1af871c808719b438d403b82422ada01ac1cb0b9a1bd2018c2ab006900560348014805f064c0e686f48057073c08586f4804330bc01089bd033a2672010c195035e277a008c011035e06b4446401190f206cc493400f835a066c4ce400d94c20a140188009052e111403480590702003c006811d00221f3413985d1086217cc02582bb104217542a88bcb0212079c0b280ef04220082008c059088a003408e800f00d20e041428009002209cc2e880f5086217cc03f88210baa2f2c084803480230034018802e801b003c034838100b20a140188009046e03041f181d900221f3413985d1086217cc27f85a30092089c049800d0941004614282370182076403483e3001e0e04004805504e6174407a81a5086217cc03f8b350baa154402d84ff0b46089c2af84a0801f00440078285001200ac11a820100b21114044402b850a004402c8445001e3102008c03104e61c1a007c06900aa10c400481a50ba209cc1428237018207641f1800f00c600ac01d81e7012a183c2788a2708da2d2c17284e300fa03dc060841b00b202ac06d869f0d6e04dc1df804302fe00442538355089219ec34b85490e05018e0048273050a080401d405b940a26d450881570dd900ee11b82b6801f01a402a8431001217441398285046e016c1f180c107020ad45b080e300c600ec0b5869f044e003c13083bd0785018e11b8285006e0ad202ac0310e0d013e00486f48067068452c85cc806300c401940378012080201ac39b17ae040a019ca61011500be02c80de803f00d438a80630e55006e216858b08aa0dda00cc0190169002602a8033171e0a14054857b04ee174400481f70b36112c4e2801b009e02bc00f842d07ce2c8430785bf0202141c0dc81c3038a00ba00fc05500662e3c14280a90af6006c0fb80c303f6166c2e88a890896007c13b8037178a032457a8261044e02040c381b914a20e8c23684a30c1e16fc201814c805f0b4c077802f02750156382803304ee006c048801f022e10b45ed843d088a2bb41428c210c1e2cd41eb80a90372070c0e28bef03ee15a432680ef01860f743588a2500aa0d540428a31016e087404b806f002a01943db858f0c3a1dd435087b280df08cc0a2806e812f045c36c86cd0dbe036436740918e0200c401bc01f023a1c04142803304ee1744060801b00d20e0421883e3006e07dc2f98bef0372089c130840b149501ce02c872c80df272c4308155132501b62608c34809b16542df403f881e01b4077403b809a02fa019c03303ee00da019c0330dd900de00d8090806709c400f8037022e046421e801b04420a1401983e7170e166c45a82b701aa025c2df80c30e120e0c2c486e3007e10a402a82830272050c5044033806e007c08b86e3006e00ec110807303f600cc398873702d21cca019c7090b8a00ca01dc01f02321b4201bc01b007600dc380803b003e04741f7801b00d20304142806f0195022e06b86e2807700ec018870080771c0400f811d00d200ec03981fb01161e3c00d80a30e65022e04587930dd2039c293878c8117006c051870680e70a1400d82b680770f8c1c080d2806f0a2c064859b044e110c0458a7b00762bd2019c0b901da0a0c258825d0b1e1cba00fc28504e2006c15c401d82361baa00dc01b03f6007c15982850152) (ReplayFast.packedGroup 6 0xa408c80ae8053013c021809d0002030411a80290242190415e809b0eca02bc1f480e88003011c0248121008612342448483009e01740338c530072015411a80cf000101462f7804f18a61bfc05480590ae2014446c406794c2011c38180490242010c24684890bde120c02781d3013a118c2308b190a6a0be4322405d94c2011c38180490242010c24684890bde120c02781d3013a118c23086ff00ce01746294067809e010c04e86ff14c2011c38180490242123424485ef0906074c231846100f60acc02a805d963214d4322805b81c61c1a02ac5ef0e0a05c407c826d00a10126021848d170d010e0218a6108c2119402a8049000610ac242847d1816144c22b804f002228bc516812100b201a411a80a50122227202cc015100d010e02a8003090a1184232804908fa144c027812100b20044021805b0e09010e021804e80b30154001842b090a302c2898b2102c602bc37f804f0242039a02ac463009e048402a806700410156027805382420102025c17518b901262808002804b0c440124039860600e403e804e80732d3c1b88a3a80470e041f6401b8c8a1c0a00cca490651004e33385870a362e7a008c32d0111003e32b8a270be500262728be08003000408f40038006027c02740038012015402780110036000c2a684df010a09cc0ad40038072013c02a800902b6013c02a8009001e006c00982b105660aac0fe80110046021404a8003000a012427185510aa603bc5d4817105ca03cc035808d003221b2024c5830c0d006e027804b0012004c02a801b0556056a00dc04f002202e400480551156236c0ef88ca801f00240098055009e003c02a8009027e013a008c48900120154027813f009e1224004801300aa003e15880cc8013004c02a804f09ca003c08b800900360044044808508fa00e402482b30c0e05c4039404981be013a008c273001e0a1c00882b700aa013c11a807e8023004c139801b0d7a2bb4004800f022e01540278047131a0314008401b801e0a1c22184e5009e121404285e90036263434480d2803713940278485010a020c0078287056e006c11a80228037020c043400989ca013c00480850912004c02a801b0566014a00dc4e5009e0024042848508fa12240098055020a1c8403482b100b10026009800f09ca0154027827300361c8400488530a3611f4242804380de0acc03440098026003c027801b0e4209cc143805500860acc2ea8008808709cc1438113022e110c02782b7016602fc2e881fd0aa22c7401183b900d217a4087401b84e60a1c00d85d50012263457a401b89ca0124027400f89ca004c0278043001e006c39080470112012605680c50a362a0408282410566002200dc043003610b4027843d00aa2054069400f801e011c429401b8036013a021c4e500260154027804304e60ac4042848900b1010e0218081014d010e03b8013023a139402a804f010e0acc2a681fd131a15442a982ab0166031c2b3834f00e2010c02e85d10116235446588a1117a055c024408b8e4201a42f4808b035a20cc41a8414811720a441584148087004c08e8055009e0214242804300d20064390886c810f015403740778026047402a885300de1394027808915da146c242847d10a6031400980550566263407a804300d21c84008ca6306f20044469406981f205c40d689ad137e169c4dd405b82e60412029c2af1161010e12181048027013c009801b808e0222009c013008e012c02d804300360b32021c013009e011c429804b00aa22c4023804b009e03d40098aed10a601544c6804300a5016e00980470096214c02a805a80372634025804f01ea10f42c586a3089a006c1d683af01a20d4a02dc04f012201ba029c01106f2014a009c04f00aa004c44840438a6e02e200fc0b30116036a008c35500860d4400f400f80aa016c007804f024201dc03482b3002101a6034809880ef013c03b812117c101de0278047011210b402d8a2b1581016e027812111620156629804e801f013c629800f009e0484458403186ee1c4402a400f808e1694027812101c203140188117001e134406580bb07ca13940498c53019a314c03b871b0dca016c04388e6801f013c0708c53008e048406e8a2b001d03760278bdd01ba013a007c04f008e0384044822b18a610b4090843d01f205c42f8840d009e034c00740f58112138c07b4031809e08ac0708c53008e022409082b90d46006c07a83af00620d4c1ad80f78d7a121428d4031931a00c207ac089017212140b3853681c3013c09080e081e3048421689a081db03e407681b30336108a034c069117606b44d540ed9156067446c40dd801e033602d88aa801f003c02740a789ca0182045c0c7010300145f24059807222c2023c00b00721bdc02780470dc6016400b81db022e1bec62986ff169201dc37c82c102de1c1c27c826d118a300c45f4059808e1b8c02c870080f3063c05a815a80bb090c270404780161bdc023800d801a1c02023c0790e0e2ac437c800b0dee2f6c36880170df6013c03b8c53050a2e44376805d008e20e203cc0790e02005c37d800b0dee013c01c8c5304da2aba03cc3191821019e03380ea80c303ac027403d8cae17ca00ec1a10101006639480870dcd005e005803d019a10ac19583730032048400e870b0e66013c325813101da09b4373801700c2)) (q (ReplayFast.packedGroup 5 0xc0314001800e00245178003150a0f9c34d8001009e04840648097000a08d406c804c8013001c008800f00121a6c5ed80af14c21114022400f801e116a008c0070d36298400a8706801f001c34d80010b0a161c23480228013000c196842b08ad001e08c800f08520f740098009166600440018327072e1854003804f013a04840638be08027013c007809d0242005c00380288013013c007809d0002048400380090023003c027809d00a6001e0078119009e001c00c8c52801f046408b800114c2013c09086ff015e003c0e980a1012e02d4002801d0e0601e405b89e70026012c00d801108e6008442d800300a2191200dcad900270004027800f012e04640578005024201e40b082ab016e02d400e823503a6006c216801301ca179c2d88026803716141f3804c800b000402780970142001405a81d30dfe048400d801703fa000c01580f10049006e000804f012e02d400d8025085a007c00940258002013c050800508d6018200dca610e06000402780970142001405a81d30dfe048401580b70156031c075801b004a012c028402588560092015c04f014e01ea013c03b0002013c0078097016a0074009812103a610b40728505046a009c302828501dd009e0368a80802710b411a8001009e048400185ef0046004c1f3806c803b048400b81fd000600ba008ca610002013c04b8235016a048406b802f01b217d42c4804b01da0162007c04f14c2046409080010dfe02bc00e800f008e00ac0188c5300220c2c05e8027005a11cc010c0150a51004602781190242000408b86ff015e003c023802b0062314c21580d50042035c0088333005a11cc590805f011e016c0f088ea80630104004c00900e900ae56c800f803a0aac000804f0242003c629842b145a2d6c01580b11642161c2b2803e80570074007802b009e314c215860e8057013c629842b05560004090843d08d616245c483830ac6030c077400f809e04840078a2d0053000c0204023824210b401e400f803a013c090800f000600ac023803101e20aac0008a61009e048421e846b0b122e241c180a308d2158c2078a63069e113c061400f80020484215800f0b0a008c33389a10bce10ac0278121087a030c06e400f802e10ac00e82b305560004027812107ce003c31980290982087c00085651712289c0784029802e00dc00e400f809a16fc02b8599001d007602781211162007402781210d250076014804f024200cc00e8035000a314c215860f08d603aa014c119015e00a40278121003a314c00b8033004e1bfc03285028053000400180170856013c090818f009e139456080748003013c021809d0002) (ReplayFast.packedGroup 0 0xb0dee00340908007001228bc000804f18a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16305 : (runProg 6 (evenMask 217) (s16305,get4 s16305 0) p16305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h27 h64 h72 h78 h87 h90 h93 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3997 u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R Z3998 u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R Z3999 u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R Z4000 u8 8) u26 26) u72 72) u90 90)
  have u14 := (R (R (R (R (R Z4755 u8 8) u26 26) u72 72) u78 78) u90 90)
  have u91 := (R (R (R (R (R Z4826 u8 8) u26 26) u27 27) u72 72) u90 90)
  have good : Claims4 f s16305 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5647 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z7726 u64 64) u128 128),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R u109 Z2314 109),(R Z3236 u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z6922 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1582,(R u113 Z2551 113),Z3764⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R Z7226 u64 64) u128 128),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,Z1884,Z2763,(R (R (R (R Z4833 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1041,(R Z7388 u16 16),Z1041,Z1041⟩,(R u109 (R u107 Z2129 107) 109),Z2989,Z5217⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1408 91),(R (R Z7852 u64 64) u128 128),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u45 (R u14 Z2336 14) 45),Z3451⟩,⟨⟨Z455,(R (R Z6945 u64 64) u128 128),Z455,Z455⟩,(R (R Z1649 u16 16) u64 64),(R u113 Z2616 113),Z3847⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z7297 u16 16),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z1965,Z2786,(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z1106,Z7429,Z1106,Z1106⟩,(R u43 Z2214 43),(R u107 (R u91 Z3044 91) 107),Z5305⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6765 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1457,(R u109 (R u107 Z2420 107) 109),Z3614⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z7003,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1742,Z2663,Z3880⟩,⟨⟨Z990,(R Z7323 u16 16),Z990,Z990⟩,Z2020,Z2841,Z4929⟩,⟨⟨Z1132,Z7502,Z1132,Z1132⟩,(R u107 Z2239 107),(R Z3104 u128 128),Z5411⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6805 u64 64) u128 128),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u93 Z1516 93),(R u113 Z2506 113),Z3707⟩,⟨⟨Z612,(R Z7054 u16 16),Z612,Z612⟩,(R u107 Z1819 107),(R u113 Z2712 113),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z1016,(R Z7357 u16 16),Z1016,Z1016⟩,Z2060,Z2916,(R (R Z4989 u26 26) u90 90)⟩,⟨⟨(R u23 Z1164 23),(R (R Z7632 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u107 Z2271 107),(R Z3179 u64 64),(R (R Z5622 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5651 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29),(R (R Z7747 u64 64) u128 128),(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29),(R (R (R (R Z1276 u17 17) u26 26) u27 27) u29 29)⟩,(R u109 Z2320 109),Z3317⟩,⟨⟨Z341,(R Z6926 u16 16),Z341,Z341⟩,(R u93 Z1602 93),(R u113 Z2555 113),Z3793⟩,⟨⟨(R Z749 u16 16),Z7261,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1888,Z2771,(R (R (R (R Z4837 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2175,(R Z2997 u90 90),(R (R Z5241 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6346 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1412 91),(R u109 Z2356 109),Z3460⟩,⟨⟨Z489,Z6967,Z489,Z489⟩,Z1656,Z2645,Z3860⟩,⟨⟨Z922,(R (R (R Z7306 u16 16) u64 64) u128 128),Z922,Z922⟩,Z1982,(R u23 Z2797 23),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z1110,Z7444,Z1110,Z1110⟩,(R u43 Z2224 43),(R Z3073 u64 64),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6773 u16 16),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u93 Z1495 93),(R (R Z2459 u16 16) u64 64),Z3619⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z7008 u64 64) u128 128),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1768,Z2671,Z3884⟩,⟨⟨Z995,(R Z7330 u16 16),Z995,Z995⟩,Z2038,(R Z2866 u64 64),Z4936⟩,⟨⟨Z1142,Z7523,Z1142,Z1142⟩,(R u43 Z2243 43),(R u45 Z3119 45),(R (R Z5438 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6862 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u14 Z1533 14),(R u113 Z2512 113),Z3713⟩,⟨⟨Z616,Z7109,Z616,Z616⟩,Z1837,(R u113 Z2719 113),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z1020,(R Z7363 u16 16),Z1020,Z1020⟩,Z2077,Z2946,Z5045⟩,⟨⟨(R u23 Z1203 23),Z7655,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u107 Z2275 107),Z3201,(R (R Z5630 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5868,Z35,Z35⟩,⟨(R u91 Z1388 91),(R (R Z7790 u64 64) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u109 Z2326 109),Z3352⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u93 (R u91 Z1611 91) 93),Z2574,Z3810⟩,⟨⟨Z776,Z7284,Z776,Z776⟩,(R u109 Z1924 109),Z2775,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z1098,Z7406,Z1098,Z1098⟩,Z2200,(R u43 Z3011 43),(R (R Z5245 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6476,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1432,(R u109 Z2361 109),Z3498⟩,⟨⟨(R Z509 u90 90),Z6977,(R Z509 u90 90),(R Z509 u90 90)⟩,Z1665,Z2650,Z3868⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z7311 u16 16),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z1987,Z2816,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z1114,Z7456,Z1114,Z1114⟩,(R u107 Z2229 107),(R Z3078 u64 64),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,(R (R (R Z6778 u16 16) u64 64) u128 128),Z181,Z181⟩,(R u93 Z1500 93),(R Z2482 u128 128),Z3637⟩,⟨⟨(R Z586 u16 16),Z7023,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1777,Z2675,(R (R (R (R Z4738 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1001,(R Z7337 u16 16),Z1001,Z1001⟩,Z2047,Z2879,(R (R Z4953 u26 26) u90 90)⟩,⟨⟨Z1147,(R (R Z7577 u64 64) u128 128),Z1147,Z1147⟩,(R u43 Z2247 43),(R u109 (R u93 Z3141 93) 109),(R (R Z5611 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6905,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u93 Z1547 93),(R u49 Z2523 49),Z3735⟩,⟨⟨(R u109 Z659 109),(R Z7176 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1862,Z2734,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1026,(R Z7368 u16 16),Z1026,Z1026⟩,Z2086,Z2958,Z5054⟩,⟨⟨(R u23 Z1210 23),Z7662,(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u45 Z2300 45),(R Z3207 u128 128),(R (R Z5639 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6168 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1394 91),(R (R Z7816 u64 64) u128 128),(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u45 Z2332 45),Z3433⟩,⟨⟨(R u1 Z414 1),Z6937,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1626,(R u113 Z2603 113),Z3830⟩,⟨⟨Z822,(R (R Z7292 u64 64) u128 128),Z822,Z822⟩,Z1943,Z2782,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z1102,Z7414,Z1102,Z1102⟩,Z2204,(R u107 Z3033 107),Z5284⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6730 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1446 91),(R u45 (R u43 Z2394 43) 45),Z3557⟩,⟨⟨(R u43 Z519 43),Z6992,(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1674 u128 128),Z2654,Z3876⟩,⟨⟨(R u91 Z971 91),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1991,(R Z2836 u87 87),Z4921⟩,⟨⟨Z1125,Z7475,Z1125,Z1125⟩,(R u107 Z2234 107),(R Z3100 u128 128),Z5406⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6792 u64 64) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u93 Z1510 93),(R Z2486 u128 128),Z3675⟩,⟨⟨(R Z591 u16 16),(R (R Z7033 u64 64) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1782 u97 97),Z2680,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z1005,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1005,Z1005⟩,Z2051,(R Z2891 u128 128),(R (R Z4985 u26 26) u90 90)⟩,⟨⟨(R u23 Z1159 23),(R (R Z7617 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u43 Z2251 43),(R u109 (R u93 Z3150 93) 109),(R (R Z5616 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z6917 u16 16),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R (R Z1571 u78 78) u90 90),(R u49 Z2528 49),Z3760⟩,⟨⟨(R u14 Z677 14),(R Z7183 u16 16),(R u14 Z677 14),(R u14 Z677 14)⟩,Z1870,Z2754,(R (R (R (R Z4829 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1030,(R Z7379 u16 16),Z1030,Z1030⟩,(R Z2099 u72 72),Z2978,Z5203⟩,⟨⟨Z1240,(R (R Z7681 u64 64) u128 128),Z1240,Z1240⟩,(R u45 Z2309 45),Z3211,(R (R Z5643 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5648 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z7737,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u109 Z2315 109),(R Z3260 u128 128)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z6923 u16 16),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R u23 Z1592 23),(R u113 Z2552 113),Z3765⟩,⟨⟨Z724,Z7229,Z724,Z724⟩,Z1885,Z2764,(R (R (R (R Z4834 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1042,(R Z7390 u16 16),Z1042,Z1042⟩,(R u109 (R u107 Z2140 107) 109),(R Z2994 u90 90),(R (R Z5237 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6296,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1409 91),(R u45 Z2337 45),Z3452⟩,⟨⟨Z459,Z6959,Z459,Z459⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2617 113),Z3854⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z7298 u16 16),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z1975,Z2787,(R (R Z4881 u8 8) u72 72)⟩,⟨⟨Z1107,Z7430,Z1107,Z1107⟩,(R u43 Z2221 43),(R u107 (R u91 Z3045 91) 107),Z5306⟩⟩,⟨⟨⟨Z139,(R Z6766 u16 16),Z139,Z139⟩,Z1458,(R u109 (R u107 Z2421 107) 109),Z3615⟩,⟨⟨(R u107 Z551 107),Z7004,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1754 u33 33),Z2665,Z3881⟩,⟨⟨Z991,(R Z7325 u16 16),Z991,Z991⟩,Z2021,Z2853,Z4931⟩,⟨⟨Z1134,Z7503,Z1134,Z1134⟩,(R u107 Z2240 107),Z3105,(R (R Z5433 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6824,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1517 93),(R u113 Z2507 113),Z3708⟩,⟨⟨Z613,(R Z7055 u16 16),Z613,Z613⟩,(R u107 Z1827 107),(R u113 Z2713 113),(R (R (R (R Z4771 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1017,(R Z7358 u16 16),Z1017,Z1017⟩,Z2061,(R u113 Z2924 113),(R (R Z4990 u26 26) u90 90)⟩,⟨⟨(R u23 Z1166 23),(R (R Z7642 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u107 Z2272 107),(R Z3181 u64 64),(R (R Z5623 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5652 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R Z7775 u64 64) u128 128),(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,(R u109 Z2321 109),Z3328⟩,⟨⟨Z344,(R Z6927 u16 16),Z344,Z344⟩,(R u91 Z1604 91),(R u113 Z2556 113),Z3794⟩,⟨⟨Z752,Z7263,Z752,Z752⟩,Z1889,Z2772,(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z1095,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1095,Z1095⟩,Z2176,(R Z2998 u90 90),(R (R Z5242 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6348 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1413,(R u109 Z2357 109),Z3462⟩,⟨⟨Z500,(R (R Z6970 u64 64) u128 128),Z500,Z500⟩,Z1659,Z2646,Z3861⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z7307 u16 16),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1984,(R u23 Z2802 23),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z1111,Z7449,Z1111,Z1111⟩,(R u43 Z2225 43),(R Z3074 u64 64),(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R Z6774 u16 16),Z165,Z165⟩,(R u93 Z1497 93),(R (R Z2460 u16 16) u64 64),Z3620⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z7015 u64 64) u128 128),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1771,Z2672,Z3885⟩,⟨⟨Z996,(R (R (R Z7331 u16 16) u64 64) u128 128),Z996,Z996⟩,Z2043,Z2867,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z1143,(R (R Z7530 u64 64) u128 128),Z1143,Z1143⟩,(R u43 Z2244 43),(R u109 Z3134 109),(R (R Z5439 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6885 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u14 Z1535 14),(R u113 Z2515 113),Z3715⟩,⟨⟨Z617,(R (R Z7172 u64 64) u128 128),Z617,Z617⟩,Z1849,(R u113 Z2720 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z7364 u16 16),Z1021,Z1021⟩,Z2078,Z2947,Z5046⟩,⟨⟨(R u23 Z1205 23),Z7656,(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u107 Z2276 107),Z3202,(R (R Z5631 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5872,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1389 91),Z7792,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u109 Z2327 109),Z3357⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z6933,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,(R u93 Z1614 93),(R u49 Z2576 49),Z3823⟩,⟨⟨Z809,Z7287,Z809,Z809⟩,(R u109 Z1925 109),Z2777,(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z1099,(R (R Z7410 u64 64) u128 128),Z1099,Z1099⟩,Z2201,(R u43 Z3016 43),(R (R Z5246 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6598 u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1433,(R u109 Z2363 109),Z3506⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6978,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1668,Z2651,Z3873⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z7315 u16 16),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1988,Z2819,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z1115,Z7457,Z1115,Z1115⟩,(R u107 Z2230 107),Z3080,(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,Z6779,Z187,Z187⟩,(R u93 Z1503 93),Z2483,Z3639⟩,⟨⟨(R Z587 u16 16),(R (R Z7026 u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1778 u97 97),Z2676,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z1002,(R Z7338 u16 16),Z1002,Z1002⟩,Z2048,Z2882,Z4961⟩,⟨⟨(R u23 Z1154 23),Z7593,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u43 Z2248 43),(R u109 Z3143 109),(R (R Z5612 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6908,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1549 93),(R u49 Z2524 49),Z3756⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7178 u16 16),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1866,Z2748,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1027,Z1027⟩,Z2089,(R Z2968 u26 26),Z5056⟩,⟨⟨Z1216,Z7663,Z1216,Z1216⟩,(R u45 Z2301 45),(R Z3208 u128 128),(R (R Z5640 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6230 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1395 91),(R (R Z7831 u64 64) u128 128),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u45 (R u14 Z2333 14) 45),Z3434⟩,⟨⟨(R u65 Z434 65),Z6940,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1636,(R u113 Z2604 113),Z3835⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z7293 u16 16),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,Z1949,Z2783,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z1103,Z7419,Z1103,Z1103⟩,Z2205,(R u107 (R u91 Z3035 91) 107),Z5290⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6732 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1447 91),(R u45 (R u43 Z2395 43) 45),Z3561⟩,⟨⟨(R u107 Z542 107),Z6997,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1675 u128 128),Z2659,Z3877⟩,⟨⟨(R u91 Z982 91),(R Z7320 u16 16),(R u91 Z982 91),(R u91 Z982 91)⟩,Z1993,(R Z2837 u87 87),Z4922⟩,⟨⟨Z1128,(R (R Z7482 u64 64) u128 128),Z1128,Z1128⟩,(R u107 Z2235 107),(R Z3101 u128 128),Z5407⟩⟩,⟨⟨⟨Z191,Z6794,Z191,Z191⟩,(R u93 Z1513 93),(R u49 Z2490 49),Z3680⟩,⟨⟨Z602,(R (R Z7035 u64 64) u128 128),Z602,Z602⟩,(R u43 Z1789 43),(R u49 Z2682 49),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1006,(R Z7348 u16 16),Z1006,Z1006⟩,Z2052,(R Z2892 u128 128),(R (R Z4986 u26 26) u90 90)⟩,⟨⟨(R u23 Z1160 23),Z7623,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u43 Z2252 43),(R u109 (R u93 Z3151 93) 109),(R (R Z5617 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z6918 u16 16),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1572,(R u49 Z2530 49),Z3761⟩,⟨⟨(R u14 Z688 14),(R Z7184 u16 16),(R u14 Z688 14),(R u14 Z688 14)⟩,Z1875,Z2756,(R (R (R (R Z4830 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1031,(R Z7381 u16 16),Z1031,Z1031⟩,(R Z2101 u72 72),Z2983,Z5206⟩,⟨⟨Z1242,Z7683,Z1242,Z1242⟩,(R u45 Z2311 45),(R Z3232 u64 64),(R (R Z5644 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5649 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z7740 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u109 Z2316 109),(R Z3261 u128 128)⟩,⟨⟨Z300,(R Z6924 u16 16),Z300,Z300⟩,(R u93 (R u91 Z1599 91) 93),(R u113 Z2553 113),Z3767⟩,⟨⟨(R Z747 u16 16),Z7234,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1886,Z2768,(R (R (R (R Z4835 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u107 Z2141 107) 109),(R Z2995 u90 90),(R (R Z5238 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6304,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1410 91),(R u45 (R u14 Z2338 14) 45),Z3454⟩,⟨⟨(R u14 Z466 14),Z6961,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R Z1651 u16 16) u64 64),Z2626,Z3858⟩,⟨⟨Z883,(R Z7301 u16 16),Z883,Z883⟩,Z1979,Z2795,(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z1108,(R (R Z7433 u64 64) u128 128),Z1108,Z1108⟩,(R u43 Z2222 43),Z3052,Z5312⟩⟩,⟨⟨⟨Z141,(R Z6767 u16 16),Z141,Z141⟩,Z1459,Z2435,Z3616⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z7005,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R Z1755 u33 33),Z2667,Z3882⟩,⟨⟨Z992,(R Z7327 u16 16),Z992,Z992⟩,Z2032,(R Z2861 u64 64),Z4932⟩,⟨⟨Z1137,Z7507,Z1137,Z1137⟩,(R u107 Z2241 107),(R u45 Z3108 45),(R (R Z5435 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6828 u64 64) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u93 Z1518 93),(R u113 Z2508 113),Z3710⟩,⟨⟨Z614,(R Z7056 u16 16),Z614,Z614⟩,(R u107 Z1828 107),(R u113 Z2714 113),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z7360 u16 16),Z1018,Z1018⟩,Z2063,(R u113 Z2928 113),Z5030⟩,⟨⟨(R u23 Z1172 23),(R (R Z7651 u64 64) u128 128),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u107 Z2273 107),(R Z3182 u64 64),(R (R Z5624 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z7778,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u109 Z2323 109),Z3339⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z6928 u16 16),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u91 Z1605 91),(R u113 Z2557 113),Z3799⟩,⟨⟨Z773,(R (R Z7264 u64 64) u128 128),Z773,Z773⟩,(R u45 Z1892 45),Z2773,(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z1096,Z7399,Z1096,Z1096⟩,Z2177,Z2999,(R (R Z5243 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6356,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1430,(R u109 Z2358 109),Z3465⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6973,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1662,Z2647,Z3863⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z7308 u16 16),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1985,(R u23 Z2805 23),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1112,(R (R Z7452 u64 64) u128 128),Z1112,Z1112⟩,(R u107 Z2226 107),(R Z3075 u64 64),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R Z6775 u16 16),Z175,Z175⟩,(R u93 Z1498 93),Z2472,Z3632⟩,⟨⟨Z565,Z7018,Z565,Z565⟩,Z1774,Z2673,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z999,(R Z7333 u16 16),Z999,Z999⟩,Z2044,Z2870,Z4947⟩,⟨⟨Z1145,Z7569,Z1145,Z1145⟩,(R u43 Z2245 43),(R u109 Z3137 109),(R (R Z5441 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6900 u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u14 Z1539 14),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3719⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z7173 u16 16),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1853,(R u113 Z2726 113),(R (R (R (R Z4786 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1022,(R Z7365 u16 16),Z1022,Z1022⟩,Z2080,Z2952,Z5049⟩,⟨⟨(R u23 Z1206 23),Z7658,(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u107 Z2277 107),(R Z3205 u128 128),(R (R Z5636 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6098 u64 64) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1390 91),(R (R Z7793 u64 64) u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u109 Z2328 109),Z3359⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z6934,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u91 Z1617 91),(R u49 Z2579 49),Z3826⟩,⟨⟨Z810,(R (R Z7289 u64 64) u128 128),Z810,Z810⟩,(R u109 Z1930 109),Z2778,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨Z1100,Z7411,Z1100,Z1100⟩,Z2202,(R u107 Z3028 107),Z5280⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6600 u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1444 91),(R u45 (R u43 Z2383 43) 45),Z3536⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z6980,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1672,Z2652,Z3874⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R Z7316 u16 16),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z1989,Z2834,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z1122,(R (R Z7460 u64 64) u128 128),Z1122,Z1122⟩,(R u107 Z2232 107),Z3093,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6781,(R Z188 u72 72),(R Z188 u72 72)⟩,(R u93 Z1504 93),(R Z2484 u128 128),Z3641⟩,⟨⟨(R Z588 u16 16),(R (R Z7030 u64 64) u128 128),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1780 u97 97),Z2677,(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z1003,(R Z7339 u16 16),Z1003,Z1003⟩,Z2049,Z2885,(R (R Z4981 u26 26) u90 90)⟩,⟨⟨(R u23 Z1157 23),Z7601,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u43 Z2249 43),(R u109 Z3145 109),(R (R Z5614 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z6913,Z247,Z247⟩,(R u93 Z1554 93),(R u49 Z2525 49),Z3758⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7179 u16 16),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1867,Z2749,(R (R (R (R Z4800 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1028,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1028,Z1028⟩,Z2092,(R Z2972 u26 26),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z1219,Z7669,Z1219,Z1219⟩,(R u45 Z2306 45),Z3209,(R (R Z5641 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z6232 u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1400 91),(R (R Z7848 u64 64) u128 128),(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u45 Z2334 45),Z3437⟩,⟨⟨(R u65 Z437 65),Z6941,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1646 u16 16),(R u113 Z2605 113),Z3842⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z7294 u16 16),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,Z1956,Z2784,(R (R Z4878 u8 8) u72 72)⟩,⟨⟨Z1104,(R (R Z7422 u64 64) u128 128),Z1104,Z1104⟩,Z2206,(R u107 (R u91 Z3041 91) 107),Z5291⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6748 u16 16),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1448 91),(R u109 (R u107 Z2409 107) 109),Z3601⟩,⟨⟨(R u107 Z545 107),(R (R Z7000 u64 64) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1677 u128 128),Z2661,Z3878⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z7321 u16 16),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z1994,(R Z2838 u87 87),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z1130,(R (R Z7485 u64 64) u128 128),Z1130,Z1130⟩,(R u107 Z2236 107),Z3102,Z5408⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6798,(R Z192 u72 72),(R Z192 u72 72)⟩,(R u93 Z1514 93),(R u49 Z2496 49),Z3683⟩,⟨⟨Z603,(R (R Z7036 u64 64) u128 128),Z603,Z603⟩,(R u107 Z1815 107),(R u49 Z2693 49),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z1008,(R Z7353 u16 16),Z1008,Z1008⟩,Z2055,Z2893,(R (R Z4987 u26 26) u90 90)⟩,⟨⟨(R u23 Z1162 23),Z7628,(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u107 Z2269 107),Z3158,(R (R Z5619 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z6919 u16 16),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u23 Z1580 23),(R u113 Z2549 113),Z3762⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1880,Z2757,(R (R (R (R Z4831 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1032,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1032,Z1032⟩,(R u45 (R u43 Z2103 43) 45),Z2984,Z5207⟩,⟨⟨Z1245,(R (R Z7684 u64 64) u128 128),Z1245,Z1245⟩,(R u45 Z2312 45),(R Z3234 u64 64),(R (R Z5645 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5650 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1275 u17 17) u26 26) u27 27) u29 29),Z7744,(R (R (R (R Z1275 u17 17) u26 26) u27 27) u29 29),(R (R (R (R Z1275 u17 17) u26 26) u27 27) u29 29)⟩,(R u109 Z2317 109),(R Z3262 u128 128)⟩,⟨⟨(R u23 Z320 23),(R Z6925 u16 16),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u93 Z1601 93),(R u113 Z2554 113),Z3774⟩,⟨⟨(R Z748 u16 16),(R (R Z7237 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1887,Z2769,(R (R (R (R Z4836 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨(R u93 Z1077 93),(R Z7393 u16 16),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2155,(R Z2996 u90 90),(R (R Z5239 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6332,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1411 91),(R u45 (R u14 Z2339 14) 45),Z3456⟩,⟨⟨(R u14 Z472 14),Z6962,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1653,Z2628,Z3859⟩,⟨⟨Z921,(R Z7303 u16 16),Z921,Z921⟩,Z1981,(R u23 Z2796 23),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z1109,(R (R Z7443 u64 64) u128 128),Z1109,Z1109⟩,(R u43 Z2223 43),Z3067,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z6769 u16 16),Z161,Z161⟩,(R u93 Z1493 93),(R (R Z2458 u16 16) u64 64),Z3618⟩,⟨⟨(R u107 Z556 107),Z7007,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1756 u33 33),Z2669,Z3883⟩,⟨⟨Z993,(R Z7328 u16 16),Z993,Z993⟩,Z2035,(R Z2865 u64 64),Z4935⟩,⟨⟨Z1138,(R (R Z7511 u64 64) u128 128),Z1138,Z1138⟩,Z2242,(R u45 Z3117 45),(R (R Z5436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6847 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1519,(R u113 Z2511 113),Z3712⟩,⟨⟨Z615,(R (R Z7106 u64 64) u128 128),Z615,Z615⟩,(R Z1833 u97 97),(R u113 Z2718 113),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1019,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1019,Z1019⟩,Z2066,Z2942,Z5044⟩,⟨⟨Z1201,Z7653,Z1201,Z1201⟩,(R u107 Z2274 107),Z3189,(R (R Z5627 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5852,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z7783,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u109 Z2325 109),Z3351⟩,⟨⟨(R Z348 u72 72),(R Z6929 u16 16),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u93 (R u91 Z1610 91) 93),(R u113 Z2558 113),Z3800⟩,⟨⟨Z774,(R (R Z7271 u64 64) u128 128),Z774,Z774⟩,(R u109 Z1918 109),Z2774,(R (R Z4868 u8 8) u72 72)⟩,⟨⟨Z1097,Z7403,Z1097,Z1097⟩,Z2178,(R u43 Z3005 43),(R (R Z5244 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z6384,Z87,Z87⟩,Z1431,(R u109 Z2360 109),Z3467⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z6975,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z1663,Z2648,Z3866⟩,⟨⟨(R Z932 u81 81),(R Z7310 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1986,(R u23 Z2807 23),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z1113,Z7455,Z1113,Z1113⟩,(R u107 Z2228 107),(R Z3077 u64 64),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R Z6777 u16 16),Z176,Z176⟩,(R u93 Z1499 93),Z2476,Z3633⟩,⟨⟨Z579,(R (R Z7021 u64 64) u128 128),Z579,Z579⟩,Z1775,Z2674,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1000,(R Z7335 u16 16),Z1000,Z1000⟩,Z2046,Z2878,Z4951⟩,⟨⟨Z1146,Z7574,Z1146,Z1146⟩,(R u43 Z2246 43),(R u109 Z3139 109),(R (R Z5442 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6901 u16 16),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1541 u26 26) u29 29),Z2522,Z3733⟩,⟨⟨(R u109 Z657 109),(R Z7175 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1858,Z2731,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z1025,(R Z7366 u16 16),Z1025,Z1025⟩,Z2083,Z2957,Z5050⟩,⟨⟨(R u23 Z1208 23),(R (R Z7659 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u107 Z2278 107),(R Z3206 u128 128),(R (R Z5638 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6100 u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1391 91),(R (R Z7796 u64 64) u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u45 Z2330 45),Z3432⟩,⟨⟨Z406,Z6936,Z406,Z406⟩,Z1625,(R u113 Z2602 113),Z3829⟩,⟨⟨Z813,(R (R Z7291 u64 64) u128 128),Z813,Z813⟩,(R Z1939 u97 97),Z2780,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z1101,Z7413,Z1101,Z1101⟩,Z2203,(R u107 Z3031 107),Z5283⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6715 u16 16),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1445 91),(R u45 (R u43 Z2393 43) 45),Z3553⟩,⟨⟨Z512,(R (R Z6981 u64 64) u128 128),Z512,Z512⟩,(R Z1673 u128 128),Z2653,Z3875⟩,⟨⟨(R u91 Z970 91),(R Z7318 u16 16),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1990,(R Z2835 u87 87),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z1124,(R (R Z7467 u64 64) u128 128),Z1124,Z1124⟩,(R u107 Z2233 107),(R Z3099 u128 128),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6788,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u93 Z1505 93),(R Z2485 u128 128),Z3654⟩,⟨⟨(R Z590 u16 16),Z7032,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1781 u97 97),Z2679,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1004,(R Z7341 u16 16),Z1004,Z1004⟩,Z2050,Z2889,(R (R Z4982 u26 26) u90 90)⟩,⟨⟨(R u23 Z1158 23),(R (R Z7604 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u43 Z2250 43),(R u109 (R u93 Z3147 93) 109),(R (R Z5615 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z6916 u64 64) u128 128),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1560,(R u49 Z2527 49),Z3759⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7181 u16 16),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1869,Z2750,(R (R (R (R Z4828 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1029,(R Z7378 u16 16),Z1029,Z1029⟩,(R Z2098 u72 72),Z2973,Z5202⟩,⟨⟨Z1238,(R (R Z7672 u64 64) u128 128),Z1238,Z1238⟩,(R u45 Z2307 45),(R Z3210 u128 128),(R (R Z5642 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6248 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1407 91),(R (R Z7851 u64 64) u128 128),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u45 Z2335 45),Z3439⟩,⟨⟨(R u65 Z440 65),Z6942,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1648 u16 16) u64 64),(R u113 Z2614 113),Z3843⟩,⟨⟨(R Z826 u78 78),(R Z7295 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1962,Z2785,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z1105,Z7425,Z1105,Z1105⟩,(R u43 Z2213 43),(R u107 Z3042 107),Z5301⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6764 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z1449 91),(R u109 (R u107 Z2419 107) 109),Z3613⟩,⟨⟨(R u107 Z547 107),Z7002,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1731,Z2662,Z3879⟩,⟨⟨Z989,(R Z7322 u16 16),Z989,Z989⟩,Z2017,Z2840,Z4928⟩,⟨⟨Z1131,(R (R Z7488 u64 64) u128 128),Z1131,Z1131⟩,(R u107 Z2238 107),(R Z3103 u128 128),Z5410⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6801,(R Z193 u72 72),(R Z193 u72 72)⟩,(R u93 Z1515 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3684⟩,⟨⟨Z606,(R Z7053 u16 16),Z606,Z606⟩,(R u107 Z1818 107),(R u113 Z2708 113),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z1009,(R Z7355 u16 16),Z1009,Z1009⟩,Z2057,(R u49 Z2902 49),(R (R Z4988 u26 26) u90 90)⟩,⟨⟨(R u23 Z1163 23),(R (R Z7629 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u107 Z2270 107),Z3176,(R (R Z5621 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R Z6920 u16 16),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u23 Z1581 23),(R u113 Z2550 113),Z3763⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z7201 u64 64) u128 128),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1882,Z2762,(R (R (R (R Z4832 u8 8) u26 26) u72 72) u90 90)⟩,⟨⟨Z1039,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1039,Z1039⟩,(R u45 (R u43 Z2114 43) 45),Z2986,(R (R Z5209 u26 26) u90 90)⟩,⟨⟨(R (R Z1248 u72 72) u87 87),(R (R Z7687 u64 64) u128 128),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u109 Z2313 109),(R Z3235 u64 64),(R (R Z5646 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16305 ok16305)
