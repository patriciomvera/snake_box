import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 936856480001851440) (lf 57349)) (node (lf 8191210140627843104918) (lf 1144021520219095098) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119311039013061) (lf 8855301933377975222302) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990819) (lf 936836692550746120) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3162443) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703019) (lf 112159850332176) (lf 3288703019) (lf 3288703019)) (node (lf 8191291231262545068174) (lf 139650862661696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 765688905688498188) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3539321) (lf 13892722831) (lf 13892722831)) (node (lf 135252682358934) (lf 113259898847256) (lf 135252682358934) (lf 135252682358934)) (node (lf 102762974726248130400632900) (lf 8265096218100487585864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 882793497827508244) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910035) (lf 10939727900) (lf 1677910035) (lf 1677910035)) (node (lf 35738356228145) (lf 1008908577555300380) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810587) (lf 129756533358700) (lf 1810587) (lf 1810587)) (node (lf 17248985325) (lf 1044949473497514064) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1335435) (lf 3473695) (lf 140753863868464) (lf 1335435)) (node (lf 1008911880453079192) (lf 1144024269602144328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99740291179273090748661770) (lf 113261241024556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241445) (lf 140746615554056) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3391829) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 8265042144118633463824) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 131955220676686) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 1098955282677366796) (lf 16175177957) (lf 16175177957))) (node (node (lf 26939175837705) (lf 9663963152) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015911276715) (lf 7822284261949826400280) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 1144030862041350228) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 1153025968144105492) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 954875276826345500) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 17181696038) (lf 6241820701) (lf 6241820701)) (node (lf 141304358985975) (lf 1153014974101405732) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 11611185285) (lf 83572547584016) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114897932) (lf 7822320301741961707564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577798375) (lf 6789041407241773760524) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (node (lf 12752076942) (lf 10200776728) (lf 12752076942) (lf 12752076942)) (node (lf 132505178595529) (lf 7822347331036307374138) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 8781713105571002810380) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114909770817673) (lf 10939990040) (lf 114909770817673) (lf 114909770817673)) (node (lf 173727132631084) (lf 10603446300) (lf 173727132631084) (lf 173727132631084)) (node (lf 2023575) (lf 122606285062156) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 140748495519780) (lf 8523800691) (lf 8523800691))) (node (node (lf 7969822190145161576596) (lf 12482797626) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7822338331541218279556) (lf 1144037459110920220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 116012436029488) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 8707908128071660404772) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 15570763912) (lf 1143993478645252112) (lf 15570763912) (lf 15570763912)) (node (lf 8117504253868195217548) (lf 105565599039546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257865) (lf 1062937482385784844) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3285391) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920815357025861650) (lf 8855148807692109463576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8265082710607389065360) (lf 8265069192104676802624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762366017742) (lf 882783596853985294) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 15944596496403) (lf 286748) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114341567) (lf 94566053412892) (lf 17114341567) (lf 17114341567)) (node (lf 15101272217) (lf 950352989795991572) (lf 15101272217) (lf 15101272217)) (node (lf 8523833459) (lf 17181179952) (lf 8523833459) (lf 8523833459))) (node (node (lf 837756402512576650) (lf 16107044899) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486430125394151096454) (lf 113260301500446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 6051162634893771505672) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 8707691958588081111082) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1044949469739221040) (lf 155659)) (node (lf 88521357598865) (lf 954868685058244672) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595131529) (lf 8265096195010743402526) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 7231862342004387381256) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3391821) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 131951059927056) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 8560054939110678544396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 171531867521081) (lf 10201530392) (lf 171531867521081) (lf 171531867521081)) (node (lf 9003002018649834406084) (lf 8855365009061525962828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 140748226986004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563207) (lf 10603487262) (lf 2080563207) (lf 2080563207)) (node (lf 141300197744801) (lf 927847081589604380) (lf 141300197744801) (lf 141300197744801)) (node (lf 1728715) (lf 17181179987) (lf 1728715) (lf 1728715)) (node (lf 1153058959936815324) (lf 140751448309840) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1153052358839484472) (lf 7158066364012550996100)) (node (lf 303139) (lf 1144026468625399884) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 11543707692) (lf 15772278987) (lf 15772278987)) (node (lf 16443547845) (lf 1153025967338799112) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125901) (lf 8265060158517142978576) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418129) (lf 131955623329876) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177901) (lf 1153022669072302092) (lf 16175177901) (lf 16175177901))) (node (node (lf 10035389073414974177288) (lf 878304191582781456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001260109995) (lf 8265042148516679974936) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827033) (lf 1144046255204139120) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 8781587009179482718228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 918828887084204067) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681079912863791333380) (lf 1144026463994478620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843421) (lf 950363986388828202) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106334) (lf 1044925280483147812) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 1153052362329145452) (lf 10000375941)) (node (lf 161630826807302) (lf 8855121781696298680336) (lf 161630826807302) (lf 161630826807302)) (node (lf 130305886871749) (lf 9371846803936382615596) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108016365787996358) (lf 6051198665889813790732) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81000834017453136398098436) (lf 3309923) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15973466254) (lf 918817891967795224) (lf 15973466254) (lf 15973466254)) (node (lf 132505178595473) (lf 9371900854828492554298) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 1153055654421626892) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233932) (lf 864780748853870616) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35738356244511) (lf 927828389891653660) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901717) (lf 1004396184787566604) (lf 8120901717) (lf 8120901717)) (node (lf 2089207) (lf 17181179942) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 6862963501421172195358) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 129756532932656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 129749620228134) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380184383522) (lf 94567664025616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 61028331806735) (lf 116560715481146) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 738667307924226060) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 17043571204103) (lf 3457393) (lf 17043571204103) (lf 17043571204103)) (node (lf 133603213598867) (lf 7379472332187444281368) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609772716176) (lf 8265096213702441074752) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 1071934784022118414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 102265520603164) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 13422362652) (lf 12819325087) (lf 12819325087)) (node (lf 761883) (lf 116009483894820) (lf 761883) (lf 761883)) (node (lf 2089211) (lf 936849888300892216) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 1335416) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729796874309) (lf 10604183582) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 8707800044979138199594) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 140751447654448) (lf 1138821)) (node (lf 123705863954577) (lf 1080971125838446656) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262138234951729288) (lf 1008893186003435550) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 936823494652772360) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3359055) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 7527109330774125920272) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 113263388508236) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749316948012) (lf 1153014972490792972) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953526425) (lf 7600896311467144855576) (lf 12953526425) (lf 12953526425)) (node (lf 9003002017000365523092) (lf 8265096221399022469198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 855765297221910548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253527) (lf 878307491057238046) (lf 1253527) (lf 1253527)) (node (lf 140750441922720) (lf 105561169854492) (lf 140750441922720) (lf 140750441922720)) (node (lf 1663131) (lf 116009482977316) (lf 1663131) (lf 1663131)) (node (lf 137455329968348) (lf 1071986464424575084) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 1153052359242137662) (lf 2483101701)) (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 7600896322462261133356) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 8855364976076177129488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 15033368672) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906480301) (lf 8560172032700990390284) (lf 15906480301) (lf 15906480301))) (node (node (lf 79724190736521) (lf 918841536031588368) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004372998013082) (lf 8265096191712208519192) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728711) (lf 950352988990685192) (lf 1728711) (lf 1728711)) (node (lf 1675405039932162148) (lf 765702107344224292) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 88520954912905) (lf 927848737165393964) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907840344261) (lf 113257751363612) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 1062965521945559082) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 140748494602276) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 9663905808) (lf 12416491657) (lf 12416491657)) (node (lf 114912724033677) (lf 8265069181109560524844) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 8781316788803793485836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743109) (lf 3342697) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 83570937004056) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353741) (lf 8265042170506912530496) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 882793497424855054) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422724115) (lf 954870333587488792) (lf 3422724115) (lf 3422724115)) (node (lf 1432213955031851066) (lf 86869471903772) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6510288921) (lf 936825693877698572) (lf 6510288921) (lf 6510288921)) (node (lf 66528440295481) (lf 140748898172970) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959660571) (lf 13422362691) (lf 3959660571) (lf 3959660571)) (node (lf 6912860231) (lf 7822194193255813709854) (lf 6912860231) (lf 6912860231)) (node (lf 9445746397716005191888) (lf 17181696048) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3252619) (lf 828755793683021866) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 3260741) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 7600833256674315042832) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 139650460008506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255299691) (lf 8560027917512914272268) (lf 8255299691) (lf 8255299691))) (node (node (lf 87420906365067) (lf 3309941) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819308695) (lf 8264916047727113371672) (lf 12819308695) (lf 12819308695)) (node (lf 1745107) (lf 1008911877701107776) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 7674701296663068655630) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235077) (lf 109964249595932) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866527) (lf 15033171996) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007691) (lf 14161281072) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 936853186835775550) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777367054) (lf 17046683715) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 7822257243650597011486) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 639585917098639368) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 1153051258388316202) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1071986461069115440) (lf 1138823)) (node (lf 123708011454617) (lf 918844288233209928) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302231115) (lf 102266124582956) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 882780298319101960) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 3288702989) (lf 8265006115321614434320) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192783) (lf 13691191372) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 936825693676109836) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 44531361898509) (lf 44531361898509)) (node (lf 8254906427) (lf 9371783742546483036184) (lf 8254906427) (lf 8254906427)) (node (lf 680007) (lf 8855446078252865290324) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 936830091722620948) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302679) (lf 107212987891742) (lf 1302679) (lf 1302679)) (node (lf 581699) (lf 1008916274136809500) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 1062972118612672548) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 765702099828031524) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 1153052359644790852) (lf 4630618117)) (node (lf 1315075282931302404) (lf 1144037463741677664) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100344827939109294114947140) (lf 9371783753541599313964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 1153049057083326472) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559941) (lf 3440993) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819193999) (lf 9371954874934276915216) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573325) (lf 17046683768) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574823) (lf 8707800028486463782924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114909770817679) (lf 107212048367632) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362559517) (lf 8855446045267516456984) (lf 4362559517) (lf 4362559517)) (node (lf 2023647) (lf 140752454746120) (lf 2023647) (lf 2023647)) (node (lf 134706416615636) (lf 936838893184614436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715631349897) (lf 1144008871808172067) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377247941) (lf 116556286296092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 140752455024682) (lf 1843423) (lf 1843423)) (node (lf 141304358904033) (lf 8707745998485074772004) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 1006706695) (lf 1006706695)) (node (lf 12349374600) (lf 927820693310242832) (lf 12349374600) (lf 12349374600)) (node (lf 121509793800333) (lf 9371900847131911159852) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196226605860044872) (lf 87970325856268) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 774698310208405636) (lf 3309933) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161333661712) (lf 6862900447727854010392) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085524113) (lf 7822338327135587500096) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943823) (lf 140748226936846) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 900814488306286620) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272277) (lf 116009215311886) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 114359947362352) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671579275) (lf 13826023502) (lf 10671579275) (lf 10671579275)) (node (lf 13490512007) (lf 102265185058846) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397715736690848) (lf 140753059438696) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326211) (lf 1044928579018031146) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143287027277828) (lf 3375433) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772115115) (lf 9371720687753653223440) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967755) (lf 116561118134336) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 1153011673955860492) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3424633) (lf 9731956871) (lf 9731956871)) (node (lf 135252682408114) (lf 102264782405656) (lf 135252682408114) (lf 135252682408114)) (node (lf 1744981) (lf 8855355999663247949896) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1153051256509267982) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 116561319460892) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 864793387331960860) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 116012436684880) (lf 1827037) (lf 1827037)) (node (lf 16846250171) (lf 140750240350270) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 918841538850160698) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485861384) (lf 7527136360068471586846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 936853181466918960) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 1044942872669356080) (lf 90117)) (node (lf 8191210140627843104910) (lf 900827140743299136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035269) (lf 9371810767442782191646) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 140748226887688) (lf 1597603) (lf 1597603))) (node (node (lf 13490004103) (lf 3244363) (lf 13490004103) (lf 13490004103)) (node (lf 26941055131661) (lf 113259361976336) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 112163608428616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 6789167508031340363788) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 3187075) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 116558433779736) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 8855446071655795523656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 936836693356052500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 13087211548) (lf 2080579607) (lf 2080579607)) (node (lf 4362543153) (lf 1080966172666970140) (lf 4362543153) (lf 4362543153)) (node (lf 1827019) (lf 129757338665068) (lf 1827019) (lf 1827019)) (node (lf 17248985309) (lf 1062963872007028816) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1597579) (lf 3490079) (lf 1153025970560024632) (lf 1597579)) (node (lf 1008911880453079184) (lf 1008918479804039244) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893214411) (lf 116559775957036) (lf 13893214411) (lf 13893214411)) (node (lf 16443613413) (lf 7674647250169005228040) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3424597) (lf 10403029131) (lf 10403029131)) (node (lf 7315234829) (lf 8855337954478412857360) (lf 7315234829) (lf 7315234829)) (node (lf 44535388905489) (lf 13825409102) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 140746883989516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015911211163) (lf 8265006119719660945432) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 1080987063925211232) (lf 974871) (lf 974871)) (node (lf 8255348851) (lf 7674728321559367811092) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330428896601853558792) (lf 13087637548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 1008918473160097820) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 116009885630506) (lf 6241755165) (lf 6241755165)) (node (lf 141304358953199) (lf 828752495148138532) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 1153052360450097232) (lf 10000343173)) (node (lf 15369347237) (lf 6862873421732043227152) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 8265042159511796252716) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 7674485122781442850828) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15973466282) (lf 837753097467166744) (lf 15973466282) (lf 15973466282)) (node (lf 114912858284177) (lf 8265096210403906191418) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584176538450182222) (lf 9003074034455920082956) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 720655664502898824) (lf 10201096216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 173726729863196) (lf 864777994168942620) (lf 173726729863196) (lf 173726729863196)) (node (lf 9076798002143725928598) (lf 950349690724188172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 10737811494) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822186296669536392) (lf 13087752250) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412634141899923931268) (lf 131949449314332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 122609505796144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303419248833) (lf 1153051257985663012) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 127555698196616) (lf 86871082516496) (lf 127555698196616) (lf 127555698196616)) (node (lf 8707854109071898132620) (lf 109963645616186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 1071944681640542220) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 711652312061558808) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 8855365002464456196160) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 936826793187737614) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 1335324) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953575583) (lf 1144008871808172060) (lf 12953575583) (lf 12953575583)) (node (lf 14564270233) (lf 122605479002132) (lf 14564270233) (lf 14564270233)) (node (lf 8523833451) (lf 936846589766008882) (lf 8523833451) (lf 8523833451))) (node (node (lf 1946329101) (lf 16107462768) (lf 1946329101) (lf 1946329101)) (node (lf 1646665) (lf 116558836432926) (lf 1646665) (lf 1646665)) (node (lf 876579) (lf 6272523563778688778248) (lf 876579) (lf 876579)) (node (lf 3383707) (lf 7674728333653995716650) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3473689) (lf 1062963868517138480) (lf 286731)) (node (lf 106113677910169) (lf 954868679756505152) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262142083443769540) (lf 8855392005370522796062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3440973) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 9664659472) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 131954818023496) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 1581241) (lf 139648178307096) (lf 1581241) (lf 1581241)) (node (lf 8117540287063797563540) (lf 927853681478058060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 6272631656766815633428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893331) (lf 10940039198) (lf 10268893331) (lf 10268893331)) (node (lf 141300197695649) (lf 954868679756480540) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056403) (lf 17181696160) (lf 2056403) (lf 2056403)) (node (lf 140754267570412) (lf 1062977066146562152) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1089541) (lf 3227941) (lf 8560226103384309628990) (lf 1089541)) (node (lf 319523) (lf 113260637388878) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 139649520484396) (lf 13893197963) (lf 13893197963)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 8855355968876922372112) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 14228062292) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 7674701295563557027852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750796) (lf 864780748316999696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 855786745484361882) (lf 7822347312344609701912) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777863) (lf 116009886015530) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 1153035863748902932) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 918828892922937388) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681115941660810297348) (lf 954876376337989660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 950367284923760682) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 1062939679261065252) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 1153055660998295662) (lf 11074117765)) (node (lf 161635054706722) (lf 9371630615761105649680) (lf 161635054706722) (lf 161635054706722)) (node (lf 112713566560397) (lf 8855355984270085161004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 927825091356753944) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 7527172407557188288576) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 666610813397794830) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936836693155233928) (lf 878307490654584856) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823350956091) (lf 954849988058529820) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385241) (lf 116007872364556) (lf 5973385241) (lf 5973385241)) (node (lf 2023655) (lf 93469226172458) (lf 2023655) (lf 2023655))) (node (node (lf 2080612379) (lf 13087801408) (lf 2080612379) (lf 2080612379)) (node (lf 5302198343) (lf 7379472335485979164702) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457315920) (lf 129757338239024) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195139) (lf 17180262438) (lf 3195139) (lf 3195139)))) (node (node (node (lf 891795199122014343) (lf 3178821) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 10994736873683535806474) (lf 6862963493724590800912) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028197556295) (lf 123157785346106) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 7527046284777389129752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1098956382188994574) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509573) (lf 107214866432028) (lf 46731190509573) (lf 46731190509573)) (node (lf 17114325179) (lf 13690830876) (lf 17114325179) (lf 17114325179)) (node (lf 680011) (lf 122606553661476) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1062950677867495480) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 1597560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 139648580960286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1153035865225297962) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1062977062656868400) (lf 1204357)) (node (lf 123708011454623) (lf 105564055994432) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443769480) (lf 9371954882630858309662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 765686706665242632) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490069641) (lf 3408207) (lf 13490069641) (lf 13490069641)) (node (lf 3288703013) (lf 7379562399781945344016) (lf 3288703013) (lf 3288703013)) (node (lf 53331750412361) (lf 116561923440716) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429720636300764741676) (lf 828739301008605196) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 7822257240352062128152) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 8855446074954330406990) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 140747420778516) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671546515) (lf 918841536971112478) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231119008) (lf 918844280247222300) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2056347) (lf 122606552743972) (lf 2056347) (lf 2056347)) (node (lf 140753864851676) (lf 1099008062188847212) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 7822257251347178405932) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986815079) (lf 8781587002582412951560) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 927820696129224720) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553901350691461298454544) (lf 139653010145376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8855504637150434525356) (lf 8707745985290935238668) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417992845) (lf 1008913528579162128) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126002723126591642) (lf 8855392002071987912728) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023635) (lf 116007603929096) (lf 2023635) (lf 2023635)) (node (lf 1675403390463279188) (lf 90170691289124) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 101715631349909) (lf 1008913530458210348) (lf 101715631349909) (lf 101715631349909)) (node (lf 112713432342661) (lf 1144027563506122780) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 1071972721200316458) (lf 778319) (lf 778319)) (node (lf 17249067249) (lf 8707691955289546227748) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 15637880997) (lf 837748699420655632) (lf 15637880997) (lf 15637880997)) (node (lf 130306960662733) (lf 927836089292013612) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282196226605860044900) (lf 1153002877862707212) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112709673787525) (lf 3178861) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474381414416) (lf 1143997876691763224) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085556881) (lf 8855337980866691924032) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 936836692953399310) (lf 17114734831) (lf 17114734831))) (node (node (lf 82814444134824463330082835) (lf 1008913529116033048) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1432213954964701214) (lf 1144001175226662940) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8120901705) (lf 1062965519932293132) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 101165807632432) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080595979) (lf 13423370312) (lf 2080595979) (lf 2080595979)) (node (lf 98531217785703672605851654) (lf 8855211861385427648542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8302034753247350751392) (lf 140752455237700) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260675) (lf 855777391849898026) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3293509) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431499) (lf 8264916043329066860560) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 109964048269376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960523) (lf 8707601870102859120652) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 16577454265) (lf 8855211858086892765208) (lf 16577454265) (lf 16577454265)) (node (lf 1728707) (lf 1080969471739166784) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8560226076996030562318) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83572884127876) (lf 112163272884252) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564831) (lf 16107044892) (lf 1564831) (lf 1564831)) (node (lf 614427) (lf 14966587440) (lf 614427) (lf 614427)) (node (lf 17114816747) (lf 1044939577892864062) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615255) (lf 17047249022) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135754527527676485877828) (lf 8855274911780210950174) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 936846584397054000) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1099008059235991600) (lf 1204359)) (node (lf 123708011454609) (lf 954873085252239432) (lf 123708011454609) (lf 123708011454609)) (node (lf 7181279307) (lf 105564659515436) (lf 7181279307) (lf 7181279307)) (node (lf 15906709733) (lf 936823494652854280) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3539279) (lf 2885787659) (lf 2885787659)) (node (lf 7315267629) (lf 8855301925681393827856) (lf 7315267629) (lf 7315267629)) (node (lf 53331750412305) (lf 139651667968076) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 1044912086343614476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 107212047613968) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840811) (lf 7379562404179991855128) (lf 3959840811) (lf 3959840811)) (node (lf 778311) (lf 1008922872817385556) (lf 778311) (lf 778311)) (node (lf 1153054011731837136) (lf 1062930883168043028) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237127) (lf 1144021518340046878) (lf 1237127) (lf 1237127)) (node (lf 614467) (lf 1080973869248479260) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 140751649669156) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 6789167521225479897124) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 8707908152260916215888) (lf 2483200005)) (node (lf 1315106069726666786) (lf 1144046259834699888) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 100344237589254090412032012) (lf 9371810775139363586092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 720654015100207116) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583339) (lf 1143993478646005776) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595533) (lf 7600923351756606799930) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 1153035863212032012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417976457) (lf 1144021517400522768) (lf 88520417976457) (lf 88520417976457)) (node (lf 3959791645) (lf 1008889887468552216) (lf 3959791645) (lf 3959791645)) (node (lf 1826967) (lf 950340894631034892) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 1044925284241702948) (lf 2023543) (lf 2023543))) (node (node (lf 119309428072601) (lf 1144021519279570988) (lf 119309428072601) (lf 119309428072601)) (node (lf 117111747289221) (lf 1144030862041055260) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 116011227922480) (lf 1827023) (lf 1827023)) (node (lf 141304358772929) (lf 8560226089090658467876) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 15570763940) (lf 1008885487810871312) (lf 15570763940) (lf 15570763940)) (node (lf 130305886822541) (lf 1008900882584829996) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282196226605860028488) (lf 855771899526365196) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 918813498284261508) (lf 3342701) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 7084261376612771282968) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 8265060184905422045248) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 1044913185855160334) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 89620801110044) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117051) (lf 918828887084204060) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564368585) (lf 950352989393338382) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 127554087092272) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550660251) (lf 14228676692) (lf 12550660251) (lf 12550660251)) (node (lf 15503843527) (lf 105563719991326) (lf 15503843527) (lf 15503843527)) (node (lf 843877) (lf 140753462091886) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1062942977795948586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907719) (lf 3408201) (lf 9731907719) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 102264245534736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 123158187999296) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726091) (lf 76969035481100) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974287270038) (lf 105563317338136) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 64327403610181) (lf 7822347338732888768584) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510992432) (lf 1153052356020912142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 116558232961156) (lf 123158389325852) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 918836583665713180) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 122609506451536) (lf 1810643) (lf 1810643)) (node (lf 17249034485) (lf 936856485370658884) (lf 17249034485) (lf 17249034485))) (node (node (lf 105014166282383) (lf 954870335869190202) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912455614661) (lf 7600923336363444011038) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 87970057420808) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1044939574134423600) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3375385) (lf 1062957271447273520) (lf 286725)) (node (lf 8191210140627843072142) (lf 918841539252813888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455598217) (lf 8265069173412979130398) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 6272631650169745866760) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 3342667) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416811) (lf 116557896908816) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 113263120072776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 7010528436916257636364) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023577) (lf 123155503644696) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632852) (lf 1008916275747618888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1044923084413141012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910023) (lf 139651063988252) (lf 1677910023) (lf 1677910023)) (node (lf 1441187619047669808) (lf 102262634922012) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056415) (lf 130856850292846) (lf 2056415) (lf 2056415)) (node (lf 17248919773) (lf 1071971071261786192) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1335443) (lf 3522847) (lf 7674728341350577111096) (lf 1335443)) (node (lf 8265006124671624741008) (lf 1080976073842098252) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15772262603) (lf 123156845821996) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 7674674271766769500168) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3473749) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 900799098364952592) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 139651802185806) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 7674674273965792755724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398541) (lf 9664225296) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001528610987) (lf 8855301930079440338968) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 9372026976508780085344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 1153029266679037972) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 837764092583575587) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 1080976068271767580) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 122606955397162) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953151) (lf 882795691481890852) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 8781713156148537688168) (lf 11074084997)) (node (lf 15369281669) (lf 7379382255796850196496) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323595) (lf 8855337969871575646252) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 1152999579327774732) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136398098442) (lf 3228003) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15973302414) (lf 864774695634042904) (lf 15973302414) (lf 15973302414)) (node (lf 132506252353743) (lf 8855392020763685584954) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 1153051256375050252) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 173727132516380) (lf 900806791724777500) (lf 173727132516380) (lf 173727132516380)) (node (lf 6510288981) (lf 1004392886252634124) (lf 6510288981) (lf 6510288981)) (node (lf 2023667) (lf 104464342564902) (lf 2023667) (lf 2023667))) (node (node (lf 7969822190145161576584) (lf 12885426211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8412670170696942895236) (lf 139646433427484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 127557509644336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564758318907584) (lf 114354578391078) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 6862900443329807499280) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 112162668904506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241481) (lf 140748226920460) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 16308986035) (lf 94568200896536) (lf 16308986035) (lf 16308986035)) (node (lf 8855446076609906966672) (lf 927847084408291392) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 1044913185855242254) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 548892) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200686117023) (lf 12482723868) (lf 140200686117023) (lf 140200686117023)) (node (lf 761931) (lf 140751649538068) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 140749435043890) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164980977407000588) (lf 16107044931) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 40136939708425) (lf 123155906297886) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 630578717843881992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 1153029268155433002) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 1071971067906097200) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 954870336271843392) (lf 123705863954585) (lf 123705863954585)) (node (lf 7969930299079227113608) (lf 954849990474891294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3457357) (lf 13490004101) (lf 13490004101)) (node (lf 3020251149) (lf 139647641436176) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412365) (lf 13422755912) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 8781415867995595816972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 12953526425) (lf 7379535382582227583000) (lf 12953526425) (lf 12953526425)) (node (lf 9003002018649834406036) (lf 8855446073854818779212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 738671705970737172) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671562903) (lf 10603749406) (lf 10671562903) (lf 10671562903)) (node (lf 106115624272032) (lf 1008911876090232860) (lf 106115624272032) (lf 106115624272032)) (node (lf 1728667) (lf 950352990869733412) (lf 1728667) (lf 1728667)) (node (lf 140754267570396) (lf 1071984265401319528) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 872488965) (lf 3260709) (lf 8781587032269226901566) (lf 872488965)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 7379535393577343860780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 95119165653132) (lf 918813496874467344) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750363153) (lf 139652204838996) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676941) (lf 1153025967607234572) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035389090457605750792) (lf 878307490117713936) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1126004372998078634) (lf 8855364980474223640600) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023641) (lf 116009215262728) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 1153049057888632852) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88520954929301) (lf 918841537910636588) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681115943859833552900) (lf 1008919572671741980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1810645) (lf 950373881993625642) (lf 1810645) (lf 1810645)) (node (lf 9445881521099197104318) (lf 1071946878650023972) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368157466630) (lf 711647907975233552) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871693) (lf 918828890037256236) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642343) (lf 666609713886167052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446957) (lf 954846689523630104) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 7600959383852160712768) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 87970460073998) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936836693155217544) (lf 900827138058944536) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 69823350956063) (lf 1008893184392282140) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288969) (lf 122604942131212) (lf 6510288969) (lf 6510288969)) (node (lf 66528440393833) (lf 936842191719497770) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378259) (lf 13422362659) (lf 1946378259) (lf 1946378259)) (node (lf 6912811079) (lf 7527046288075924013086) (lf 6912811079) (lf 6912811079)) (node (lf 141302345441441) (lf 134155384815664) (lf 141302345441441) (lf 141302345441441)) (node (lf 3219847) (lf 936856480001851430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 7379472327789397770256) (lf 12550774955) (lf 12550774955)) (node (lf 61028197523471) (lf 131953878499386) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255283307) (lf 7231862344203410636812) (lf 8255283307) (lf 8255283307))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819308723) (lf 7600833261072361553944) (lf 12819308723) (lf 12819308723)) (node (lf 696403) (lf 9371900858127027437632) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 140747018207246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981044251920580612) (lf 107215269134364) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325087) (lf 13825064988) (lf 12819325087) (lf 12819325087)) (node (lf 1007699) (lf 14966587430) (lf 1007699) (lf 1007699)) (node (lf 2056427) (lf 140749837697080) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 17046683683) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 7084387480700872769566) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 1152998479547695112) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 8707908131370195288106) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1071984262045827120) (lf 1335429)) (node (lf 106113677861009) (lf 107215269593152) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443753096) (lf 1080950780041494558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 7231889363602151653384) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 3440975) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 7527136352371890192400) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 123158993305676) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148748914294828) (lf 855760899175481356) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341811) (lf 8264979098121896673304) (lf 4228341811) (lf 4228341811)) (node (lf 974937) (lf 1008919574282502222) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 765693303735009300) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237139) (lf 954870333990141982) (lf 1237139) (lf 1237139)) (node (lf 140750441873568) (lf 927851479636181020) (lf 140750441873568) (lf 140750441873568)) (node (lf 9224371956932425629850) (lf 1004417077119418404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 140753327358060) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1153035866970128452) (lf 1409392645)) (node (lf 1466531) (lf 123156242038880) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 8855274919476792344620) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274567) (lf 9002947931467330224136) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559947) (lf 3375457) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 8855446040869469945872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461164236816) (lf 16107110512) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 1080971122617221136) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227823600260169882) (lf 954846691940007960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 936823494854443016) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 855774099891798052) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394325) (lf 1080971124496269356) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377215173) (lf 1008922871206674460) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 1098994318964588586) (lf 1040479) (lf 1040479)) (node (lf 17249067233) (lf 7674728330355460833316) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7231862348606289805445) (lf 3178813) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637717129) (lf 900799095143366672) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323533) (lf 8265096202707324796972) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960349040712) (lf 738678309214519308) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155863667154988) (lf 6346391613663047041048) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 132505178579089) (lf 900825486644019264) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 1044923084010487822) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 1080971123154092056) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 11543085084) (lf 12953575611) (lf 12953575611)) (node (lf 5973286937) (lf 1099000914021089292) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164312) (lf 104464342564912) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959676955) (lf 13691805772) (lf 3959676955) (lf 3959676955)) (node (lf 13893181639) (lf 774706005379743774) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191840) (lf 140752455336016) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 882798990016774186) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143286557491204) (lf 3342661) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 8855211853688846254096) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 112163071557696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 8781388846397831544844) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577454259) (lf 774702706844860440) (lf 16577454259) (lf 16577454259)) (node (lf 1990867) (lf 7600977402648716738632) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 1153035863346249742) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954846693886673028) (lf 113260637044764) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2089151) (lf 983068) (lf 2089151) (lf 2089151)) (node (lf 1007643) (lf 122607895838776) (lf 1007643) (lf 1007643)) (node (lf 17114816699) (lf 1062953976402378814) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615247) (lf 878307492936286266) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135164195684672269221896) (lf 9371783745845017919518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 1152999579059339272) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 1062950674377408560) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 140753326932016) (lf 1597575)) (node (lf 864779649745617040) (lf 1008916280780783688) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5167996939) (lf 109962706092076) (lf 5167996939) (lf 5167996939)) (node (lf 16443580645) (lf 1044909887320358920) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3293521) (lf 5033271307) (lf 5033271307)) (node (lf 3020201997) (lf 7527172381168909221904) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434513) (lf 116562057658446) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726093) (lf 1062926485121531916) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898505) (lf 774698303698001936) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873643) (lf 7527136356769936703512) (lf 8254873643) (lf 8254873643)) (node (lf 778263) (lf 9371954912317672259668) (lf 778263) (lf 778263)) (node (lf 1153054011731804368) (lf 1071938082557001748) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 11543085091) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 109959216431132) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 140752454975524) (lf 6510321693) (lf 6510321693)) (node (lf 14093884494345342271550) (lf 7674611236765148987428) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 8781695128555888640080) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 139651063988344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827885064449117683724) (lf 7527172396562072010796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 6272532573176966791180) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3490145) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419471) (lf 711652306021744664) (lf 16040419471) (lf 16040419471)) (node (lf 114912858316945) (lf 864793391090106426) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 8707908114877520871436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697043081) (lf 107212584484888) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362444829) (lf 9371954879332323426328) (lf 4362444829) (lf 4362444829)) (node (lf 2023623) (lf 1004384090159480844) (lf 2023623) (lf 2023623)) (node (lf 8121147507) (lf 1062939682751217700) (lf 8121147507) (lf 8121147507))) (node (node (lf 6789122479188201341064) (lf 12482723875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182341) (lf 1080987063388209180) (lf 125908377182341) (lf 125908377182341)) (node (lf 2089183) (lf 116011630624816) (lf 2089183) (lf 2089183)) (node (lf 17248952545) (lf 8707800041680603316260) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 15570600072) (lf 1080943082922541072) (lf 15570600072) (lf 15570600072)) (node (lf 130306960629901) (lf 9371954890327439704108) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404873) (lf 882793497290637324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1378133375235407890) (lf 7822131139562495524888) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 132506252353681) (lf 8855355995265201438784) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 140747018125326) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 107212987154460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 954857684640038940) (lf 1581247) (lf 1581247)) (node (lf 14564368537) (lf 140752454795278) (lf 14564368537) (lf 14564368537)) (node (lf 13872496542763149099064) (lf 129753110380592) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 109961766567966) (lf 13893165191) (lf 13893165191)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 1098971775351783466) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499207) (lf 3424585) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 105562780467216) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 131954281152576) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 1062926485121449996) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 3473785) (lf 10671497359) (lf 10671497359)) (node (lf 135252279705750) (lf 109961363914776) (lf 135252279705750) (lf 135252279705750)) (node (lf 51132995510293) (lf 8265069196502723313736) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510795824) (lf 738678309751390228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116558434312324) (lf 131952334995484) (lf 116558434312324) (lf 116558434312324)) (node (lf 4362592313) (lf 927843783054671900) (lf 4362592313) (lf 4362592313)) (node (lf 1810635) (lf 127557510103144) (lf 1810635) (lf 1810635)) (node (lf 17249034477) (lf 1044942876427747396) (lf 17249034477) (lf 17249034477))) (node (node (lf 87421577519247) (lf 1008913531397734458) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595147973) (lf 7822284265248361283614) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 855771899257929736) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1071961172301299760) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 140750642249776) (lf 90119)) (node (lf 8191210140077751713934) (lf 954868679756480547) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668906181) (lf 927828392710619166) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 738665108900970504) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3375437) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 123154966773776) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092016033906830) (lf 116561655005256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 7231889365801174908940) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3277179) (lf 13892706443) (lf 13892706443)) (node (lf 171528109367320) (lf 131951596797976) (lf 171528109367320) (lf 171528109367320)) (node (lf 134704470204565) (lf 8265069198701746569292) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 1071944682177413140) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080563219) (lf 774706000279396382) (lf 2080563219) (lf 2080563219)) (node (lf 141300197744825) (lf 918839882200645660) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826971) (lf 134154579869812) (lf 1826971) (lf 1826971)) (node (lf 16443613405) (lf 1098992669026058320) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1153049060304551992) (lf 1597587)) (node (lf 1008911880453030032) (lf 112163273244748) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13758980235) (lf 131952938975276) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 7674701293364533772296) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3539285) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 7600977371862391160848) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177933) (lf 8707691942095406694412) (lf 16175177933) (lf 16175177933))) (node (node (lf 44533509398537) (lf 13087408144) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816351084699) (lf 9371810764144247308312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 1144037459111116896) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8560226080294565445652) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 900814488306286627) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 55530505183301) (lf 112158239719452) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305037) (lf 950360687853895722) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 936838887815643172) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 1153052362060709992) (lf 13221568645)) (node (lf 1026915284114751620) (lf 7600743184681767469072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 900814491527741484) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 720657313635139596) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136196747268) (lf 3260771) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130854635782286) (lf 900803493189877784) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573265) (lf 954865383637680186) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 1153052355886694412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936828446616682632) (lf 878304192119652376) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 918821190502694940) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 950352989259120652) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 114359947362342) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161560200) (lf 12886237248) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412670172895966150788) (lf 94568603549726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348696) (lf 127558314950704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 127550328537126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 10994520700901422022666) (lf 711647914015047696) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 113262180548666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145161) (lf 6272631652368769122316) (lf 16175145161) (lf 16175145161))) (node (node (lf 17043571204107) (lf 3441009) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308920467) (lf 6862963498122637312024) (lf 16308920467) (lf 16308920467)) (node (lf 8855446076609906933904) (lf 9371873836529263165504) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 1062927584633159694) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944596496389) (lf 1597468) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564859) (lf 12885426204) (lf 1564859) (lf 1564859)) (node (lf 1007709) (lf 140752454844436) (lf 1007709) (lf 1007709)) (node (lf 13946306040905086091322) (lf 855785095008075832) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 131951999451166) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8560226092389193351210) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1098992666072973360) (lf 1106053)) (node (lf 106113677910161) (lf 1008913531800387648) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560226109437932765320) (lf 8855446048566051340318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 3490125) (lf 10268844169) (lf 10268844169)) (node (lf 7315234859) (lf 7084387473004291375120) (lf 7315234859) (lf 7315234859)) (node (lf 62127843434573) (lf 139651399532616) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429734148749317144620) (lf 9002776796880513089548) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892837519) (lf 3408255) (lf 13892837519) (lf 13892837519)) (node (lf 1515673) (lf 7527109335172172431384) (lf 1515673) (lf 1515673)) (node (lf 9002984002601856041108) (lf 1008918474770874444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 8707601874500905631764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893319) (lf 13087522846) (lf 10268893319) (lf 10268893319)) (node (lf 140750441922744) (lf 1080969471201902620) (lf 140750441922744) (lf 140750441922744)) (node (lf 2056395) (lf 1004396186398179364) (lf 2056395) (lf 2056395)) (node (lf 140754267504860) (lf 140753058922600) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1153049060707205182) (lf 1409359877)) (node (lf 417827) (lf 1080980471888609364) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 7527109346167288709164) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303844) (lf 8265069165716397735952) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843385361) (lf 131956428636256) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906676909) (lf 7674728317161321299980) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605734408) (lf 900827137522073616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1126004372998078618) (lf 9371873814539030609944) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777815) (lf 122606285029384) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 1153052356423565332) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715631349911) (lf 927836086473162787) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747322053) (lf 1080977167783411740) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810637) (lf 1044951123436044330) (lf 1810637) (lf 1810637)) (node (lf 9445881518900173848766) (lf 1098968476816900132) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 11074183301) (lf 11074183301)) (node (lf 1324114368157466630) (lf 774698303697944592) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 9371864818334892130348) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738633) (lf 8707529812508821061644) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695672337) (lf 1080947480969052184) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 7822320312737077985344) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 855771899660582926) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 918841536568459288) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 1080950779503951900) (lf 69823216705567) (lf 69823216705567)) (node (lf 8120967257) (lf 1004410478438940684) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393785) (lf 1062942981286101034) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1946378251) (lf 13423108168) (lf 1946378251) (lf 1946378251)) (node (lf 4899528711) (lf 7600833264370896437278) (lf 4899528711) (lf 4899528711)) (node (lf 141302345375905) (lf 17181597744) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227907) (lf 140753058463782) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 7527046280379342618640) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 12483231802) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 7674584201973245181964) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789794823) (lf 3277173) (lf 43432789794823) (lf 43432789794823)) (node (lf 16577405107) (lf 7822194189957278826520) (lf 16577405107) (lf 16577405107)) (node (lf 679955) (lf 8855446067257749012544) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 7674674275065304383502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235091) (lf 109955994902556) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 14227767324) (lf 17114325179) (lf 17114325179)) (node (lf 679963) (lf 116009886548010) (lf 679963) (lf 679963)) (node (lf 2056379) (lf 882809991307231294) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613777399822) (lf 17046986878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333810761) (lf 7379535385880762466334) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876131) (lf 720654014831771656) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 9003074050948594499626) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 140753058463792) (lf 1597573)) (node (lf 123705863905425) (lf 1144021520621748288) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663051) (lf 1144001175227400222) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 7674611221371986198536) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 7600923328666862616592) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 131955086458956) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177963) (lf 882782497342357516) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175854093) (lf 3539327) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341803) (lf 8855274908481676066840) (lf 4228341803) (lf 4228341803)) (node (lf 729111) (lf 9371954909019137376334) (lf 729111) (lf 729111)) (node (lf 1153054011731837160) (lf 828743699055116308) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 954873077803057180) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 140753461575790) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 1153049061109858372) (lf 2483134469)) (node (lf 1351717) (lf 123158389522528) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 837764096744439852) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 1153035862943596552) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3408225) (lf 42333143932939) (lf 42333143932939)) (node (lf 129753983254668) (lf 1008885489422041104) (lf 129753983254668) (lf 129753983254668)) (node (lf 114912858317001) (lf 139654083887216) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574827) (lf 8560226075896518934540) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520417992841) (lf 89619862323216) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362559533) (lf 9371900836136794882072) (lf 4362559533) (lf 4362559533)) (node (lf 1827015) (lf 936823495659749384) (lf 1827015) (lf 1827015)) (node (lf 16443547861) (lf 882795697656070180) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 107213927415852) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853765) (lf 1080980466318344220) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 140751649718314) (lf 778271) (lf 778271)) (node (lf 17249067201) (lf 8560172045895129923620) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1105927) (lf 3195197) (lf 1105927) (lf 1105927)) (node (lf 15637880969) (lf 918813493921284112) (lf 15637880969) (lf 15637880969)) (node (lf 130306960629957) (lf 954857687056285740) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282196222757368004680) (lf 765699906978791436) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835717) (lf 3244397) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155862660481040) (lf 86871619387416) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353737) (lf 7600977398250670227520) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 1071944681774759950) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 107212585238552) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 837764092583575580) (lf 12953575611) (lf 12953575611)) (node (lf 8120901657) (lf 140752454778892) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164280) (lf 107762877497392) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671579283) (lf 13825761358) (lf 10671579283) (lf 10671579283)) (node (lf 15503794375) (lf 9371720695450234617886) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005126304) (lf 1071984262045827155) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 936842186350526506) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277830) (lf 3227975) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12550758539) (lf 774698308798349328) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 113262583201856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 9002749775282748817420) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 104465954128022) (lf 9371720692151699734552) (lf 104465954128022) (lf 104465954128022)) (node (lf 1728659) (lf 8265060189303468556360) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 1153049057485979662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558434312338) (lf 116559171977244) (lf 116558434312338) (lf 116558434312338)) (node (lf 17114325151) (lf 17046683676) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608356753915930) (lf 116011631378500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 1071961175657136190) (lf 16846315707) (lf 16846315707))) (node (node (lf 105014166282395) (lf 900827140340645946) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527527676485877768) (lf 7379562407478526738462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 140749836845104) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 140753461166128) (lf 1204363)) (node (lf 1008894837821472912) (lf 1080973874818842696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214667) (lf 112161729380396) (lf 5302214667) (lf 5302214667)) (node (lf 15638241477) (lf 1062924286098276360) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3375445) (lf 2885804043) (lf 2885804043)) (node (lf 7315234853) (lf 7600959357463881646096) (lf 7315234853) (lf 7315234853)) (node (lf 53331750395977) (lf 123159127523406) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726061) (lf 1071933684510490636) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 878296495001272336) (lf 44533509398543) (lf 44533509398543)) (node (lf 94905178124557991190806554) (lf 7600923333064909127704) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 974919) (lf 1080980466855444564) (lf 974919) (lf 974919)) (node (lf 1153054011597586640) (lf 140747420860436) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31337759301641) (lf 11544059948) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 927853678659469340) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 116009885581350) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 8707628904894762926116) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 1153049061915164752) (lf 4630814725)) (node (lf 1315106069256880132) (lf 6346364587667236257808) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939109294114947084) (lf 7600959372857044434988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 639588116121894924) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 774702701744455704) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573321) (lf 7822320309438543102010) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 1153049057351761932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114909770817677) (lf 10200834072) (lf 114909770817677) (lf 114909770817677)) (node (lf 1423172670513840156) (lf 774706000279355420) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1630359) (lf 116009215295500) (lf 1630359) (lf 1630359)) (node (lf 8523817079) (lf 1098968479770247204) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969714099905612644488) (lf 12483584058) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670172896167502018) (lf 123153356161052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 122608700391472) (lf 1826975) (lf 1826975)) (node (lf 17248952513) (lf 1153035864822644772) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3244351) (lf 2617368583) (lf 2617368583)) (node (lf 127555698196616) (lf 79172890492944) (lf 127555698196616) (lf 127555698196616)) (node (lf 8707854109071898132676) (lf 9372026947921477763116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 936836692819181580) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828891648401546) (lf 3260783) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378164162030886946) (lf 8264852997332330070040) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 8855446076609906966728) (lf 7822347334334842257472) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718415) (lf 765690005200125966) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 107213926793244) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 1080958476085461020) (lf 12953575583) (lf 12953575583)) (node (lf 15101272265) (lf 116009215361044) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 130852622024752) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 15503777927) (lf 112160789856286) (lf 15503777927) (lf 15503777927)) (node (lf 876647) (lf 720652915320127496) (lf 876647) (lf 876647)) (node (lf 3514795) (lf 140748897255466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268778631) (lf 3457353) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131685) (lf 109960827043856) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 12885884992) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 140746883907596) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 3506553) (lf 113810124972175) (lf 113810124972175)) (node (lf 135252682408086) (lf 112160387203096) (lf 135252682408086) (lf 135252682408086)) (node (lf 64327135043605) (lf 8855365006862502707272) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 87970862727188) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 131954482479132) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 954865381221548060) (lf 4362592305) (lf 4362592305)) (node (lf 2056413) (lf 127558315409512) (lf 2056413) (lf 2056413)) (node (lf 16846332141) (lf 140750643003460) (lf 16846332141) (lf 16846332141))) (node (node (lf 8191075032088930599054) (lf 1080971125435793466) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 110514274869385) (lf 8265006123018195828766) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 882793497022201864) (lf 1990851) (lf 1990851)) (node (lf 3358995) (lf 140750239547440) (lf 3358995) (lf 3358995)))))))
set_option maxRecDepth 524288 in
private def p35678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x379c0a38383022e0d7453e4283920a1fba031c31d1c2218e471988f11c2e08b40318007013e09246f988350f9a20fc1418317057e389a031ce110c7238cc2ef88f11c2e08b4877826b107e1f3441a824900be37cc15f8e271c2223c470b822d21de177c135883f0f9a20d4124806300be20f43e4884f10860c7431c863b0c7a09843258e251c3634dc69a838105aa0b4c18483070aae149445487e30fea239409480b30df21a2c159431d9c2218e471985df11e2385c11690ef063a09a41358317013e1f7646d8e26863b386c71283831c2218e4719863b0c7a177c4788e17045a43bc69b8d35107a20fc3e487cd109e20d418483070492155c031852511561f744888e0122120c5c18e8e370f36389c3d383891875442670d838311e2385c11690ef04d220f43e488550681441e4788e17045a43bc70d8833106a1f243e68843107e0a0c13583170cea389c71982ed057e38946f9838313551f1e3e3800c9357045c16948f1a20e26ac7128e1b0462444c3108e11048e012c88a82bd0572389c1c088f1221220cc82a87c90cfa215488890ef222f0c4c1a051159bce43bc70d8df3028e045c53451099c2226ac71290ef1c360e04884511393560982887c1dd065d441e70d89ab1c4a0e0c15390ef220e0af482a8e1122130b5487a88f0a20f386c4d58e2507060a946f390ef1be6045c1699107108526ae8778e1b04a63844717822b0c6e443c4d582a51bce0aec15e8e271be60dfc02f8117049a20cc481884305a526ae887868322120c4c1298e2f21de08c413d8011014a26aa3e5c7cb0019443e1298e2f1c3638cc3769109062643bc118910f184e1c64313867d048e4446008827aa21f094c7178e1b1c661bb488482a7054a38c438c8de7221e388c18a8e27057237cc0a381171511443e1298e2f1c361bb4335910f21f30dfc87c510f84a638bc30490ef21fe386a884d10f04a638bc70d8e330dda4424153826d0e3231b2884c2531c5e386c8878e330dda43bc1188c270e32189c123804b009e44246f3510f84a638bc7088637045643bc70d82bd1be6017c12688330f92215415d8e2706fe0d02886c7c91066200a885c8f310b144266fb81e316a9441e3e488331c2223c6115824b049218e402f8e33057a37ca424c39d078f116c1e3445788ae11242ca480f920621223f0c7e1101d1f5e3eb88f08f2719ac318868f0bca234c48188c28f171e2c2bf8792a20b01a42a15103873a0f1a880c397075a1ccc43888ef91c223ba87fc68f05aa43ec46a50fd8fde43ee4828844a1a708c486950f985da389a868c15921b1236e15f8df28fb71f6c46d4837920620ca3e8c7d1106d26ae11882470c5a38ac3138e311c36379c233843713564342465c5e50fb6232a877c27d1c3608c487782470c4e0a6c71850f78cde09a233cc6790cf61652141c27d0506386a876ce1704fa43b470d50f59066240c42150f38c0a00a43a590f183360bfa877c04b1bce0a6470d50ed84a638447178637049620d43e6883f05070a0c1348de70cde0aac718428381360a0c13350eb906a43a6482883e867f078c04d828d067e099c86f8854a1cf1f3441a824aa1cb20fc3e688352199438e1ce80530c5a0f0a870c39d00a618b41e248038456092a3ebc7d71005437e481883ca1bb19f4359484b906a241442550db8a5e0bfa233c5af08cd1fce45987f28fe31fc4437c8f310dd436639382eaa1af23cc41550d58d0e02c413d50d38c561c9c1758013048d26ae32589ab048e189c71882bd0de61c6462548c58fa223142f250d19bce37cc0a3811714dd433e2d285590ba54336116805f0499432e3fa90c9921a206a863c63f20d1431631f8668a18718943c450c18e4e1ce254fca9f21864304250848b15612a7e86290c11546123c54f50c5a18a33e42488cfea18b12a424e8cf4a18712bc25184971a1143065538aab092a2a7220ac05b082942fe13082590c4219a285ec0b10b2942ee39f875b21730e1447c88fb10c942de47e90b591d621fa859c5b90abe13642e950b197ba2fa43288be6a15f00740078629078942b62dc84f10ab2150a855c5b90972108c24050a98b764212853cfab08663e9a203c40707fa150a852c67f0dc1428e3bc87770c0942868368207213f076401444158c6e093a207c4150a56103a3d2c39d0a0e18a41e346818f4a1f1233fc6810cfe165284ec5630385426e2b181c4a13322dc32dc9091141196632d85db0cb1425e2d0850303ca228e45188fb102942562ce81e50b8a424e4098909116d424620c843a913310ac24347df8fbe226228ec5230a3a1e62847c5bb07aa108c25b8480a11b09b4163508b8ede42261368330a10f16e425f908587aa1212841c3d50b7212fc24050818eea1eb283fc5b90996169c2e8507d8ede1e4283dc42308bd41e62de87490eea1ec483bc2bd066141d640d890d100941ce2db81d50eca07bc838c79920df208c45f8914865b1d2c30241c78d0e16520dec1c70a5e06f2195c32d0b260caa836c19303ae081a835c2430cca096a834c61d0cd1419e34e86ad0c09419616884a9017a04aa831c69f0d5e1812830c1db0401417e4f589e90c09417604781bea0b716c42a285990b8d416610081d702e5415e2cd84a7087541567198e310dd2386a829c5b1096215442e550518146029c2ca504f845208f2826c04901b5) (ReplayFast.packedGroup 6 0x474e0ef84270b2947461b791c09bef16f46fb51cf8eaa47363958790a3973c7c0d98ff6a37f1d6c35d91bf11f91ff643487fc9123243444851c98c7e1b820d5c04101b1068e0d585170345471e3de84d6a29716e4106914aa38316f48e0513b89e244ea8e2c0bd092204aa708c4f11c21470e1d88466a3831ecc36987aca37f1bfc474c8eb11d146f62d786a70f1146ee1da8508a3730da48dbc19903b616fc8309161040d46d64318384a313152c8c451b38d4e16bc3c8507986d6076c83c91aca3631d948d7c34f20e316d48385197a32e1d628d6c5bf0332076c10351ab8ca20fda8d4c0bd03c9469e3df838ea34b1cac3c551a3884616528d0c16f0051467e345879085f3145c3aa42f785ee150417c519da2da1d52838d07103d946363a4918ca33706442ae81c0a31b16f43db918ca1f716fc87d512181f2052a6fbc36b1bed38be0f68e2f070915e62c08579224146662dc87c32305465e32d88f690a7242442951958dae46428c9d11511e922a648688a90a4946463a187470c0914362ae850c89af16e426b855f0ba1463e489889791d6225a8c6c7690f55462e03781a8a31305a40d3518781be02f473251858a9e16742e3518389ba175a83bd077228146063e0917aa2ff16fc1b89060a2fb1ed48bdc5a90ba945e62a991778ca21d6a8b9d0a322e5170e2a684ab0b8545d627a8594a2e70d9c197833105ca441a8b8c06f047145be2648484a2db147c1fb516b8b4e13442e848c790a2179447088c6a237206c40e890d1212204444f88af03ca446c281516980de06928b2c5bf22c9459e2a684ad0b8945961ac9060a2c7040484750ef8b3a43ba8b0c0fd044d457e2c085930f21212e278884aa2bb43bc0c188c103da20964348824a2b7169c26985d2a2b316742a890ef034e455e45c880991f6202271bc90d1c6d45562d491538ede1e32715ce2b1215453e2df914ea2a312b47c4514f86da41828a6c5bf22970db471251498b7a0d9410085930f55448e891881aa28f1dcc3b88604a28b01240b9801f01c1450e27a87710e5145062de877506e21ec289fc0ff090144f6278850ca2770ebc2845139897a108c23051379ece0e0c7aa51358166050a899c4f10a1122f645f88bc91e319dc38188f0a263204c403512fa0ea069a896c18321cd44ae2de83790f5544a62d4878ca24f1ad437f51258dae1b6c30246cb8da61ea2362c6c50d96181288fc5b5223d448e48688b49c6f16d471b51218332080288fc5c7116a243471bc81b121638da88ec1d901e207fa866c54b09da4332433c8bd117e219a88dc4310aed446645a9115921a242a889c11503c944463b7910b8b5e1a9c3c750f98b7e43e2884c8b520b5441e13c8604a1f70da487cc19920c143be2a885c6a1db0f5420950e78b6e0d240ea81eca1a302f40378dde9143228443dc90910f5433e27685450a0a426482d50cd8a0a069c82ac8a11212201a71bc1ed0a461e6271ac36f0f5538ce45089091039208e45f8822902724244094e31917a22fc47f4e2f903638ae48688629c4f206c48688109c4b06348304e238b72433a11ec03f047938462d583af0a15382e1828557035120ce039883312061f926fbc7751be71d243d54d378092038269ac8ff101b22fc4064c3b814a0362478c61b0d65213e33e80a5055209ea415c2d321f620a2071c0af0b29037e06f801101c5176e885882a849708a4427885112062384419882d049609242ed8001047d236e11a90d090b7238442d4873813e09aa425c5a50a1920fe3358692907b1654828844b01c11fbe45988728fc703843eec44d08ba16523e6c3d708251f2602481728f4b19bc34947938c82181231dc6e50c750f1e372879284ff0f6401442399c3609fc481882700c6382c11482930c7a38d411c8e310c2608ea11cc0631c1608a411c862300c6382c015803f007600dc7158df71bce0e7428383c68c7b08a430b823a84ff384413f8e1a8c7719ac34745e18c36097213fc83d1066018c70582290bc209242ef8639000e017c7198df304fe09ac31d427f80c6382c13f863b857a385a2f0c0631c1608a41258e10867f156c2a1431d845208e2184c0510f490b860ef81dd005109361ab832a80c7386c031824d21f243bc4788e171c22018c1298e2f0c6e0b8418e87c91086386c16982d50dda1bcc7198e31067e0aac6f3811706121f7219fc06321de0c2c60d42e191e2385c70d82310cde38c431385e1048e012c02782e11bce37dc713822d062e0dfc19f45e191e2385c33a8e330cde38c41268e1100c6094c71786370556379c04d83091c4e0afc6f9910721990c2603188f11c2e08b418b90ec849b384403182531c5e18dc4788e17045a388c12690e7107d0936708806304a638bc31b88f11c2e43bc18d824c85c323c470b82310cde19d47188e330c4e18ea126c22d04d2099c2f080070012093442582e080c723c470b822d1c22018c71283091c4e092c41987c910aa386c1c090ef062e0d02184ce251c360e0c184463b848e0afc025911486130c24877835d18350c761168833107a0934003826a8613018c71288f11c22385c1168309049623c470b8e330cea08b48778e1b106620d43e487cd108620fc135809b1bce0aac82a838305a90c260318e2511e2384470b822d21de386c12588350f9a20fc15f8df3013e09ac3378e310556)) (q (ReplayFast.packedGroup 6 0x426684c8500a50f16742e381cb250b22d486481eaa5070794713ce2703d54a0688c85c6a4ff196c45b85c6a4fb0e94281843924f7223445252798a06196c93bc8b70b8922862cf83a51142140a2bbc577122949d623786f90fbf1f7c4765273879646aa938c193005149be31483c2828b02cc0728144a4db108c23f526b8d6a0394934c3cb08e9499e1e59265883211c2931c57308e1498607281eaa4bf171484c8504a4bb064c0ae525b8faa220a92cc7650f3148c63da9230a4af1ed46fb52558c3e0f0a929c6e508dd49462ad913ca49f2024444855723ca4622926d0550349492e09b808511c5492635a82c8a48f02940705185a30a1d52922c64b04c14406444910122de0e8c3958510a4871a0c13d5167a2ce06a2920c0530c5a091a8b3c80922cd48c63a492278ed21eaa8fbce310b95461628f83f2a2df19443ae51679172172a8acc8b50b95440643e88890ca20fcc28f875aa1ef1da43d450cfa44e1ea2850c41908dd425e02883c2a12b03f48d650738846120282cc4450b29243635d846e9213187c1df4163805e058c483c0730f971f2c3f349058086011c28549038b4a174247dc195005123e62d99230876b13c41da48f38b624562475c6152201238e2df90a091c313b484b48dd8b62425246ac5bf20b123460ea91f69193166486748c3869e41ca45fc5bb22dd22ce2d89166847b186411e48b18b62461231dc6090c7521ce1158872845b08b487b41ef8b6e07ba124c22b0491172e2d885ca85bf08bc16f42dd845e0b72135c22d04d5099e116826684d308b413443a9872e0ea21d5c39707550eb61cb83ac847708a411d44718b6611c2282c4ed0a09140627685008b9316c42e447998b6a1e620f5c5b703d507c62db81f08f3716d43cd47978b6a1e5a3cfc5b50f3d11de2d9847688eb16cc23a446f8b6611ba239c5b308e508fe114823e8aef22fc2bb43d391e60f4a3e7c8f30f9d1f2e48287ca90db24144364857920a215a414c905105122be48288d4911b23ac44647fb91d61fea292c8fb0a49222647d88f890ef242443b47d992121f62440c90911112186486888082a724340a947ff90c21ffa456c86111c522ae43088d090eb218443a489d916622723f5c8b30fd51d9e470876690a3238442845e592061792210c90308411f1e48187c6910b240c46e4767920e1d9a2f2c8c30bc9220e46485e48aef22c42bb4881915a15da43bc8af0aed14964558524884322042104801910610823ffc88508410f4e43b83d282a71ffc0a947d99002054a006c7d900191f4e3e9800c8f9f1f3c006523f8e7e46be3b281d5235d48f631b824f8456093a2e1c5b10b8507b62db81ec8b8b16c42e2513b8ab616ac89d479d8b6a1e728ddc5ad2375456e2dc915aa3071ef48c15085898242128ccc21b233145f62de917ca30316e48c050c18c56430286cc23521b142062de9080913316ec44c42478462091a1dfc39d077d0f161ce83c48e5313d4394415d89ee05722ebc5b90bad17562dc85d48ba716e42e945d18b721742288c4f10a21142e278850a8a1f13c4287442d874210b21e0c39d07810f0e1ce83c2890316ec24045d98b7217621f0c39f07c109ee119827a890716ec241447f8b7611fa242c5bb0909121e2dd84868f6316f43d847a98b7a1ea23d6c5bd0f590bae11a82ea840b16fc10241ff8b7e07fa830c5bf20c108062df8200840716fc10147ab8b7a1eaa3d7c5bd0f5d487e2af921ea35b0da48d6436186c246328a1c7432285213e119884ea1ab08cc86a507f8abe41fa836c5bf20d948ee0c581bea4730404855523783320dcc103c5bf040d48d61a39216a4670f5c2a1523183d615cc238522f8846118a916c3770af148ae3c08466a453133c20651bb89e21cdc8dd52278e6e1cd436252258ed237ca34bc6972321488e2dd83d50a8544762df911ca4430da40cc82faa43f16e42d384cb0ba5223e45f888ea2d716e48b5487b879642441fa887b111138d62de87751c69228645083f2a1df16c4877487f91d6147c43f83f681e303c407b8028a43b024420645c78b62171a69ac1a91a6a1d6a90dc4232433169c25c845e9c4b16e41068e24a42f16dc0c181eca42b12ac37f5213867230d2908ce2b0709483e0af913ca41b1db43b5860490fb23ec43e520b86722b9a904d157034548163509204a40f1ad416148698f661da4885481990d220628e3c5a9238d460e2d49182a40b1a5c30250858daa4212365c7b30ed21b2a8e0c76906f24702901c5b90b521ef42ea52018eb623d4485c90d0b6a242c3cc517b8b7245ea8f9c5bd0da647ca365c5bd0d9547fe19c8c2ca3fb16743b281d1069e447e88f91fb8a2e145483851f983ae427a8c1c5b90422460a8fbc54f0eca0d3c88f513f8b7e0f54261913ea3eb10fc345878e9be716fc1bb8df2a3e70de43d651f1912221e2842c5bf210947be0698028a10b043c842450389da140a8f6c5bf0b52158410685d4a3d7129c75d4509883210fa1dac50922760ed435951e98b7217542e891e789ba0872717c5b71c5d206e2db838510c6219448688fb103623e40f691e58a461d6a8f1c3a5206d47861e583f6a3bf22443fa51a98b4646a28eec2172165476e1d283f2909b21343eac00d11661f528e8c76f23a147662ce81cb22bb16dc8ae51d78c3618128eac183034d143627885ad0a19) (q (ReplayFast.packedGroup 6 0x202443e8889102622d488a85b10332306c1af84ed107e00240c08185033e07340e88765013a07944308797000a002c2f1891d017a1aec952886e839b29ac4d284b1039a07941a080b90fa507360e481cd040e02e496740098b4205a482d88b70cb614142818615072e22e44048813116a44542d884ed034a22a401983e500ba00240e781d10eca07944308797017a02d435d86b90d6e0f4c40041cf9026269417b82db039a07943ec87d4839b15d40e681cf0d721e5a004c0330b4213b448e807314d61f9c0e88765013a0a0c0f28861001210c4061483f8b4205a482d88b70cb614142818615117623a445c880910fa22244098a79187212c495281d103ca02e405e83a90fde236441f8121034a06040c28856907f1c0441f86fe9107416c45b83971172202440988b5222a16c40b485a111e6068c92785230302061403680330c9619443268987062629a4615899d1105261e1d18397222a168442b898703a21d9404e81e50f2e24744d380bd0d76103c4d484b7135d261e53589a51107073c0f287d586821f4e05a87d2839f15d40e787970faa220a42bc39714f226e461c81d103ca02f405a83a910ea00323ffc04b01b10c665aa936f043e3094089816918360d842d084ed20b622d445b88b91026196c40485050a061854614872d130e1d3c9d78318813b0e5c88a85a109da07443b281e510c21e5c01c809d08621ffa18cc5b118360d840d288a900660f9402e80730fce215c43683a9222e16c418c93b3179207443b28bcea76723441a043198b622f5c61c81cb23b20c645e7c1e5086221824c3c3a3072e416c45c8809116a2244089816911e6068c9278521030206140c1806d0066192c328864d130e2f5c5e58073081e1f9424484c3099e1f1c2f28bcf179a107435b846ea7630c0c612816911e64ebe0c18bc6a75b043c16453ab815600a2883c6610cca441a3ffc6bb0d6e1ffa9d4c61b0f154e9e0878486a74b193437c53a390d60ea2441c6b711054e8626286d50e394e7e2be85d0a73b20240d2539b86ba469a9ccc04722054e5e1d08594a72b0c2c1c753938da61eba9c8c8c10ffa04b29c7c357071d4e362cc85c4a717150410352a589624a92437c86f0751447e0ea834f0eca447a9c4c04b048d4e1e39f8758a70b0984041808d00514e0e33086650c094e0633b860490df21bc400537f91061fbc1d4537d8cca0ec4205537b8eea0cba9bcc6df0f614c0e075930308e54dde13c8330a6eb03ac094537381d607aa976c1d525d94dc61ae838ea6df4dbc577855118a94dbe2a5854515e14db643a8830a6d718941e1536983b204140ff53678ca2154c39f85b508320f2c35d846f112a225c9a189130ada1e5a9b2c1cb03d94d8e18781bca16f0fcc85b8754a50703ac94152cb881a4b2c209536181d64a7293dc50124f611029afc59f212249ec280535d817a0e9472e5343911221f4292875b07ee05fc1819342a6b7226c41281eea6b314944885357a62607aa855c3dd021a42aa9aad1c50dd210fa9a9c4ff07f14d46291879680d301a41f05093a126171a9a7c8ff117a171a9a6c61f04c54d2e35386a107854d2605080d8a68f1dd43d853458a7a104a9a1c06d03894d063b48790a67f0f5423f530b812a0c3c985533d8ae210fa99dc88910fa461234bc6a10d2d4ce620c8860a66f01341e053358a820702999c59108c54cc607581eea65f0f2c850532d8b32151424f83a524f14cae20b8470a4ff49fc2825329840e4c9e081810900513dae3a98f6aa51312ec2119288a4b74b843c8441b883a106c92d507b897641ea992c36b0f614c8e07b806aa247448c2e25321811e06f298fc47502361bfa98ec2e50e514c6e295853f03851ffe3ff800ca24f039408d9127090d4c6633384db081e098c02893178c5a440a98ac89711754c4e2908470a6231234850530f87461042986c19103894c2e0c8909ca613192c3aa53078a661652982c6bb08ea11cc29093038ae607aa980c3d509c94bfe33b86b2a5fb0e8c3959132a5f71ed491252f99026079297bc53d090d4ae63b487b325714a9603792a4a5eb163c3c852f3874610ea978c89712261e72977c0eb1185465e8cb8504a5db0d3c90b52eb809a0f0a974c46f231e1e5a973c80925554b962a08200a5c70f2c07592e3255549369268504a5c721f41fb47d390b61f4a954c5550e5614441d183f925520fd2970c58f08c94b7e3a58648a5bb1d241bb87b0a2571da489552db80ca025a968c73f25a14b6604b801b803605ca96bc3790eea1eaa96ac89710414b4e9068594a5a31aec3cb52cf81ca04a2966c58f08c6117c02683c4a597199488152c980920362963d067258b109422f52c3a0ce1e42960c5710f2d4afe2ba8798a57b09dc19852bb8f6a1da495cc74906ea1eaa481c55912051b1e30284290d8e11fa95bc8af11994ad639f8796a567076c10352b18086025a957c01f02e54ab636f8482a557207c44a88f8a55314843a981a8a54f006404b52a58aa219441fc83f70a42147c0d284ff0ea94a8e3b292a18e7e1e62907c72b241d11f633f847d08594a7e1ea8480a53b0f2c238529b808e0f0294cc65123394a5e2978206a52b10942ca52938126199c0a6814b081e0134948c0a101c123ee0cd88faa51f0404241522ba2760ebc915528d8202052a945c183039607aa944c6d50905) (ReplayFast.packedGroup 6 0xa747504e7985260a6473c54658026036a738d4651d360a4c7385465853a0a647d454638b5e1ab43c75461a8c20a3414e8f9ea8c33a2c1438e72a8bf081c10f545d8046005c0704a6b94d62d5c05e8c2ea4bf151492f545b8ffa2302a2cc20b0401515e05e812e96f712e42e8421984324602548cb7b018202ec5484b7b94a602fc5bd5123a24607aaa2ad0512591430e2d68737218644caa29c01f02f5514682893f301b1513e4d189670176249aa26c04902f5512e00a8017232151262d285590ba9511e2058257081951162a785c6a88716b435087370f1151062cd85c4a87f166c25285c4821716b4288410582160414014543d8b5a142aa1dc04d2873028406d54378ede1652a1ac0a501b550ce1498e78a86308c412e542f809e1442a16c1e3212150ae02780530a151a5e3c786970f1950a626694278d4e1c7a8fbd011027e3a8a8bbc54f095647dc8bb542591d21bf25e8cbd1116d508e3db8cb8a84308d4119832b137d507e4108897103e16dc07583cb0a4a15ac238541d903a4be605e85a325f1506e2ab81a6a83315c423754179112222aa0ac5590b4a5036899940d2279504e831878ea823076c10f540fa27a44cc0ac940d80a205caa05c57f0b020cc2a04c26d055d501e3ac91930f2d50162738e1109c9500e2158028a8031214241853f27ff16441034e118ab638429fec0bd1d594fee25480bd1d314fe633d842ca7ef156c20953f58be219a29f9c049009a142a867c651208d03c69ea80f08d2f1da434b90ce81e303c484fd3d5040a080c0cb909ea7e346443d753ef81e603e401453ed810a01ec0144af580962bd28cac7ab232a1eb29f5d24104b94fa62a885c6a7cf024c0a553d18caa22ac41853a9841e4ea28a4c7bf22914a4e9e89292a4ef0e942cc9091110249da9f2c6670e394f8e2c7845ea7c3076c10153df8a5e14fc20853dd8306200207dc3dd01f612029edc09308194f662fc8738a25f024c89753d78f7e442a9eac1d70326080293fc59924fd4f4e9b683a8a4bb075c92e53d18d521c7a9e7c26d05654f362d786b10f1d4f2e0eb8594a79311ec27253c78082036a9e2c48d2787106423953c18ede076c4d753bf8d521e3a9dec26d06554eee3b7832ea773163c3d6527d8d761e72938c19724e12436250841907962432929c4a10832494c93e53b781fa080a93dc5a724f54ed626385d6a2930d5c1c847bb8f7645229d9d1650a5e46029d8c55f23014ebe1208028a7530d8c972c0fd0409452697285d50a5a14bc8a45399898e3c0a9b7c55f09b2104a972c5810afe0d9497283650f55469635491a4934b169c4d252cf89b2024c2af8412a59b32dc3288c8ea54b072c90b52838d521e2a93dc4d30bad49662fc86b2a49b167c1d2927aa46b0b3c7b051b1857a1ec2897c66709b6103a88dd11b05260a1c14e8e80a237446c734828d1f31446e14082991ccd445e5e78669222717cc39c507b9d420a347ee4c5f809e316631582469897024c20746438a9e190a61cc183225e485a598c5670b8d190e2a485571661190632186410a852f5e5eb8480986f2cd42a88d1a97af0afc23f4bd58c561ce25e8c881087d2f3e30e93a88bb70a1c1498fde868b08ec2ed834486330c642e24af58c4e0aac1234a79874a140a53bc557111220243ad8523034d29d604f8266937313142eb49af86ae42224d4c26d0559269e13a8604934b13442eb49878abe175248ec3ed1efd220e71d8def02423b32437c4b10b91215e2ce81cb0532079241fc095061e064484d4005800a308a3ead399081500160028ae48fa7471c2d484d10d4e4b3488543d3874a3ad2004c6a720f5001660d800916aa00142f183d28df71cfc0c181cb2361178e185939a87a7152c0b482130436168453a8bd30396060c0c0872b0b521f048a98c350bc64bb440e881f102620240f281a5017a01bc625907f188900260048ae48633242c45a400980122d5460d86fb0faa30949b7831882fb16bc353845e82ef05f4009817686331f4c0b485a127620e3c18c834706aa1cac28283d3113e2f545e4911525450c661c7878b068e0d54353883f0e7e416c18c88b51792445492c483f8b6a05a42d084ed17aa30dc62681cb0eca446c9764819894e02f446e480182d223ca3eac005184d1bee5aa800918360d8437d87d386be4e5237dcc5d06322f5a2f1c36118bd0f4e0e581690b42141444f90c9246a0e3a18cc18302d24764479834706060e3a004c00518361efc613400596aa306c002821300122f441b08c590f822bbc0c181cb18ae1cfc8d88c33039b0d549ca409d8022025a004cc1b000a2d5457281cd0436084c00487c10b5202745e341cf8ea61bea04ec73f0396060c8d88a6903021cac8a98c1880132bd45ea854b02d21f042d485a1030629dc0c0872b22a630dc00492ed188e027440f41cd86c230aa0c0c1830396152c0b485a1249a141444f88a72192206488981ea813b20248b4400b8a8e49f2004c1cb0abe41fc2e88c4d097e02f49418c52800b308c5728c2518362d549b783610632083c185819906be05a42d0905b116e22e432d888910fa202428183a3185200143b781db235a0cc41978a691346267c05582e505c64a9460e810904f20bfc01493830a5a14f40468410800b16840b4905b116e196c28285030c2a1cb444187530e9e0e5c46087fd1172)))) (q (q (ReplayFast.packedGroup 6 0x4c04207556d83d60394243555f8b36127caaf556b87aa03d284cc49f074a42642e255698dbe1ec42c795678906121c1ea84e8aacb16f43ba90bd06614f662f493d89547127c551556386160982ab0c27904ee43ca1dac7910ab60ed29c2c23304f209dc9c19384aabf0fb4220555d8b364fa28e6c68b2399556e296852f29a5556648281beaaaf0c1457e5555830646ba876c55f097e43b2aa9c41901d607ac96a8470aaa3432488a95509c5f07541a48e2ea67b159c99e50ad8e960f6c856490b8e7e0d341c28e2f10c615d44855551869a553e9508575242d48461a592112a1941d61a48183299241d4705554da19244540f785752541552e2ab83050eb534d62ab8d34aa9312a405f868d08821c04447c88f11d9489e3da9226aa8f3eac1438fda9fdf3f843a98feeaa8b09ec2f48246aa870e7c2798542aa831a3437e553f8b7a13c42d6876920a154f606580d1005148ee2ae816f247554ee1ee84deaa73094c2018054a0bb14b42a0905caa6f3a8427f8e4caa6b062c0ae55339f4a0a7c80253358a5a4cd2a98c18f00d554be07c9526aa5b1324946552b8a6613d417582fcaa530644a8081c4aa4f0f6403555258ac602540df5523895212942478aaea37f13b42cf887680f325dc4bc802880ef1cfc8df400180ee000403c47578eae14543ae55218daa4cfaa8fc6bb0f3a463c9e1551d8322023c18781c4aa370dd43a48191061e0bfa44cc107113154661b693e0a25745ec296912aaa2f040494fc4c3253d545639f87650d764ba2a89c7690f56465429690c2aa230f2c93a550f8abe12fc2e9548183320dcc10253e789b64f9aa3fc4c70ba614ac29784810b2207fa548c59f14f129ae5488a6a8fa71ef43e9447d8afa11f2450c547114145be2a6916ea4bf33d4a3f4c37893252023ecc59924bd13be3218c36884313bc3ec415389de054a1cdc39b08414576314915c96f7169c5bd5459831a5162a39c0a528e508f6114823ca4f315142cc9278a28f06348a354d58ab2535210cc56104311eee10987baa377156c8dd550d8eca0d2c9505403890a120c1ee9402aa17170c2559165917623a4380514784164592362c7470e86451c36287ac867f13c419f550989260f2c23755078b2a11f6056847ca9c7129c22094e3271954160ed85bf0ede16bc2ca550383b607faa70c419290d44de26194e09ea744dc1be837f1ea54f6e1ce839f0ab64f6a7f4cfe90502402aa80c52d05f953fe1ab838ca4330e741d09218a9fb15642d29132a9f70e841cf84c7020212024ddc39d073e157c26c93da936326c44dd86bb136953e60608930a49b246c4bc897312e202fc926503ba0764024374903ca9ef03940368142a9eb164c3c7495792ae19444a654f38b320c623ccc34f0f3253c629181eca9df005c01180d901c253b626a817ca9d708dc14f9460a9d30c8c2ca54e78ede1e3a998c34f2661539625d817d873a0e840be4bd18b36123420c8bd12719538e44688baa9c30e741cf80910ac61032a6fc39d074216bc3538464a9bb066417f54db940a0e9450654d9945228841d28a3088570c14a0d40f581ea10ac24052538796168c2aa83a502d2140c450889f1122494aa6bc6b50c961c5aa6ac5a50a15534e1b382fea2bb141c1e24dcb8ac245f2628c21f18870c2c1c64a738b7216fc10f4a718b7616e45388a7318a2125c6214a73893612b461f4a718b7616e45398a71092629b26c9c5670aea45726c7cd9305020a4c6c74d939b260a1c6d24dc386ae213a6cccd9905260a7c6e54d999b260a6c6cc4849809a18944244d9580f609626b9cdc31b291b2636786c90c0935066b982991a8135ae11a8233066510566b982931ad508ae11584149b870a4c6e154d19ba20a4c6ce54cf846609ec2fd8028a99b005407054cb8e0a1f12a62d4c5047d09a633a82689a8b532c6a682931a89532e14e82991b2553260ea9216a98f023c13052778aa649daa62c7eb105d530e2f886b2a983161c2c29088a93f1e34a4f8790a97f2ff41d28bf69a6b060c69a54bd8fb61a3aa5dc6ed05a935d66b983831ae9528602d94a0813f027c13554b98b7a16e43e254b780b60922a59c5bb0b7e0284a5954b58cea09aaa59c131292952c630786ed0c624f4411d54af8dda52b63188654a957044c06d54a980be5282a53c05f0491529602f824ea94718fc2dd85bd0cee1c0c37054a18c72093aa4fc6a90f89527602f923ca937072c2ce81e4a71b15149c654998caa525e455883aa92b01940884037806e0c72a49c5610ba9524601b904ea91f438c1e1804704c5523620290e2a917017ca4550fd85ae43f4061548b8c6e0b5c87a824e90eb01cc3f6c8750fd94ede1b193b6a913158410b915aa90f0f2c2498470a76f083c9db5485821e46b2a41c215071950e60208131287151fea3f8cf90926342267ac4a519e95206247849519ed33d624c84ab19e951fe246849f19fd1b3636683db08fd4b4e2d792d28813102430f804707894dd62489374a8fb141445191a8a49b151c926547b82ae02a401454798a9a172a1e3c609078d51de023861f08120f0aa3ac67d0c4e0a9c3595473854a012c070547192fe19444b854078e7e501aa12c54f284a172aa37c8e911755096a1288baa8db16b42d79102a8d70f8c33454698c4a18a43c55277893e49da73cce791f620a7475154679f5e) (ReplayFast.packedGroup 6 0x142c1db8e11030606a403688b52192136cb2b958f029605341a381c90142422c07049618a9e4a4c3b789612aba22c482d85cb12ca2edc24c964492cb12249ed8965093255ec8dd86df0dae1b6c5cf89750c0a1cd489d4965a3762e944be8b29227525861b783050a9e060c45a88b92192222440491d502be5a344b081cb100207ac072833d2c9a308a4b0c54f060a22e4444880923aa057cb468183035201b4949876f02262dbc4b0896516e655ec35a86df16da1264a148b6b099e27447ac82cd16a950a624c854f030622e440481a923aa22d4448931127860174a14568d86de1dbc8dd85ad0ab644f4285872b0e6a0e743ac873b0f624494b45c23504660caab44c8b120b62eeab22d637175550a60768162a0eb060ca149075066e0ce4873806d16aa43244e888b52aba2daaa14d64918e20c143b4818316ca26fc4e188f31002057c634957b237616b42ad91250e6a44f2949c4db0f66199ca149292a4a331948478c6696531cd4b2549d1899e59124e6c5ad24a1241e6448afd2c92323c59495572d0e1dbc0c1811316d2072c45888f3116a22e44e689d102c2059c864880903d606a4abd86df00b232140768906ad0f2da4b42c33918c5563e0c1958e9653153c2ab8b28ad07078c73240fb81f60b82b40c0f3029559fe2b0951cacfb0f2c24583f4acf718943119132acf31574a8e5677809205d2b3ac89b104a07aab39c33b183541ce25e9072a5e710649795671922222243aa566fa7de050ab36c3bb08c159ae0428142a4c307249304a79894229e2b34c0650051599e05e83a511c12cc659892a0accb03cc0a1566388a24cdab30c4d31c454af695e8028a197432c0f7565f89aa119aac7c1eb03520394ac7565d900a382ab2dc15f14ed59661b793bca6630754998565783e25956072814aaca741442165651a7e6036ab27c3b7120a4fcca158054ac9b09b4160532f89164cbab25d1252af559262a7834d0e7e060caa88d932c7322d4b1c9070ac8f0354233564581aa0532b21c3b90cd1590625c85d2ac7f15842e9563d877253f2b1dc37f0dfd1a663028699084a09e434456398ad2171a3efc6ff0fbe11d2b1bc6df2af558d618291d4a61f0f24987475d8ca2154c444875d0a3e45e2b19c367061e3d9ab18c34d2c5f0d9c7bc518589424612b16c30f038149962469264ac571d24acbc36b2b2d46162cf83a50ca24612afec4192bf958a6ab28594ac4f3a8c71081151dd948ce3a59232ac1303ac20c9608ac4b16ec1ea84f50e8a150ab11c905038558863a4961f86d64d1ab0ec625077d46162a99184ac370644b0cc30f0385585e1879320ac2b1cac345907cac27154c2cf83a50a021d4c1f95611a00e3d5c2e79000ac1f0394aa655f18f7a131448147d587aa12fc2af87d5081618a4af88790ac1b1cac3aa51db8942476aaffd5ff1641582e2af84bf0ba14d6e075935b26c157de87195f7078558260f892d52bf91ee63a483750f71461628088a50cb642d447b9184a17342e43ac55658eea5594b03c3312c0b1a1c216560389224242074c0e90f8d580643e83f2abff0e9469a55fd892211c29b0c4a308324d82461c73f1185212e2ac884aabf7157c1ea84bf081909fe1cf827ea77f1ef49df55f987ce1492afbc625055d29e62cf865114f2228432d851f11ee45e2afac55927e65692ae1d20d2b8557ce47a91788fab12fc1ea855f0faa43b2af8c6250c36102a97ec65118e51d76444887d0eba4bf41f955ef878e0fcaabdc74906ea1ec295fc3050aae1cfc1a692bea7270f54abd47b98f724e4aaf6c4a9017e57ae346843ea197432c0954d359ef624247c0487f9a6a21fc40555e58b6e5792af4c51910ed579e3a487a8abcb106407584912aa607ac28c88771039578e6f38ded0b9e377aaf0c4c701f5577e3338718abbb131c71155db98c248fc64055d98d5241f2aebc61b0cd1575607282c0aba710648df48338456016c41955d18e6e44f2ae7c093028d573639b86af0f21572e1b382c8aa9f432488a954eab931cdc3508790ab8f130c85455c58ca2128437f55998002016cacc87e4ab871e3c3c6873520c557062f685f50cd156fe3208668a32f15248cb55bd85fe0bdc3a282eaab770c2c1ca5549859e552298bc053262d4d361e083bf21c6011c9a655b9874a2c4aadbc06f1c0556d6a3483beab671a3438052bf8eb223d48649115257e485aad8c04f2b1556be0ac82eaab5b31ac65995abab062c12ad4c74b0e8a418aad3c5ef0bfa1acaad2c559109649bca6a55a3880a24141e155a18d1a0b3c05f8e9c87b30f6419f52598bd64962acfc2931f85567633e827a888308c411982ac887b10f42b28440a327464c8bc525588064952acdc159065d566641b8248ab2f1b7c9a3519d8aa61944250919caa0314bca80559581d611c2814c2f705fe065417550279fee40a437690268a5314a42ca55938c4618942884d018a92154c680559187b2104aac7c06d029556362469440a633024c98c558b8c4e091aac4c1010291561e13983308d9f1b3c3244fa19fbe0a4c7d055858ed21e3aac1c73f2aa95606264928f8daa4a3aabfc5bb07aa0cfaabec26d058555ee44c84852af3043401455778b221202abac06d0c96558a34dc69b0c09436e29690da9fdf3fbc7f65573869e4a8aab8c35d071954862609520aadf123467153018822)) (q (ReplayFast.packedGroup 6 0x15b42925325a27a14442ad90e2a51f193c5b346c58d8a1eaa881cc6126f253227a8c4ab094a332a7a4c49319c537f631291029b133d441478f948c9f193c047951d2c2e1574625c30f2a5209644b2c1591203013c0bd473d874a288a327c73d0c9e0c0c18283392cae2be240dc1310559193e32785a91b121cf40e589010aa637f47a4865110360b3419c896516162be439f917911ea4454625879d23cb03948f249658672072c2a983e312ca30e46158c7102be05a40f18367195a396c06a95f49e93489c5838965196d37f69138dfd0ca20d341a4834718e227bc4f9833d06fe30ac7ad826d21ce18fc1614dfd869a32da327cd8912020f8c32786e30ca21f144e88f8f0dc63db412b82531ec23d247018f41059a016c0188bcf063a19a4413862f106e093a327c64f060a2c146c4864f060a50a439e81cb116222d48649115189607b407285231bfa2c2c3ce91e58d6a572a8dec613047537f619c830515f1193e6c4873d1202193c58289651965193e0e5855311620ce46fe91d923ca2be4583864f161537f619c834d16160d341a388b1116a43240e5818303d6039419e8c712c9a30aa6c4d2bb1b120c0c6fe4d898e9224046c487690e7a46f48bb836b0ed21d248de87b10db627744ef90e7248b0cf461251bd8ca2072c2a988b1095622ec8f288e9068e58ec3d84d89a576362495c8caea2ef0ce46354d898e7a36248bb91d9160d45de19c87490ed20d1c3d889e713c631b436d90e7067a309a6c4c7490e7a1da43d991d10f560d1c8ec88f986722be239ec73d2cfe2dc42e088f90e7a3624a8d87c513a145763a493249b131cf44808d8922ee1cfca8d8b769b1323e45b94ba980a245724b2c1830aa616dc39f834d2aa257e447a88050ade15d45d4875a8e7b362439e88f912022b045b98b770e7e5544af9473d91f224046c4896524ae2b0439e8b70a1cf422c13681dd06560b0417290d781f23dd6831953d05651cf65b98651095651e445c8a77095651e445c888922de45dc28f86510aa621f41f984ff0e760dbc9a386b50dbe1cf25c0c4ab0aa63dd239ed479116a224439e90a116d9259686b8b81257625925c0d0d725762e0286bc55321ae2b3c56186512d11435e2a9818316e619448bb84ab0a3e51e445a88b92192222443e8a7721ce45bc82ec3f302be13fc5bf8f758b5a44027b7c1c921153d1625585ca9bfb0dd47a948f991f20c0c6fe932102be023c91389011e8a2dc45bb951d069a15745b7905b265a22d45b5954d09aa59527b3c72b0b5e56e27a2c7b313a13cd613082590cc6091a6fec8f91b130c145604b3191ea2cc447f48f9a44e2dc447c8d89011e24042a9830f16ee0d34922934e9b13023c48083e30b6e1da43d98d891c061b2c296873b20ba37f47bf805122ba4d2c8de87890b5a0f026fec55307d60fb41f29479268622e25d4ce0b25420f9c9ac48f9a572489c4808f3516e23d1447c8b770c9f193c1b38f791ece37f47b894790e1a22d4b0782c891f30d341a3864b0aa62b4c0c18ba9116a22e486488911012382c03683e707e254b47b78bb304da575447c4ba98b965574244849317522ecc211928e9edf0974a968bb30796124ca3c88b52192224447c80e50582050c0a58277009613540704f458aa63d149a78b769e8b0d345bb4f35a572489cad692b916ee59245604dfd9eaa1b8c1f1811307d20fc424f8f6f1bfa0214128934b1e8a3cd47ba82970d2a522c46b8ecf21ae04c4a488e5a915b22b441d52158ca24852b46c50b24de44f2b09c49f2c2558ee35a963aad1312ac0ea834923ca51e2988c3cb28f222d44489310ad0f0d9c84651e5916a22e4864888923ca07b29a7c73f24021d6c2b3934ea4031cfc9005379868e4de2b32c339162d57e618281830aa616dc39f9551069a41c447a8805242e15b43ad8e0b2bf2207aadcc6a720f923aeadc8b0e8e7b154cb3294791172222443e875b0a3e1cf41f983f7006623aab32c4ab09262ebab2bc3671ea503ce0799051028554fea9f9664ab1f158c0b8964e9663445445e8b309203563c480951d061e556ab22c2e302f5566611a8300ab1f5a1c41f8900a9630a4ca5852278b521ef426e85d6920324042d490b315fa24042d490b30306155c18292bb191e4afcaa8872b100a2da48ea918902be212c643507586de45f42969226939b1cac42549078cce1f12480c901120e2c124b0c7352639241e48089070306155c182896119664afcaa8872b100a2dc48ea918902be27346534961a0ea0c142ab876f120e044c1b789612af6024c36d8dfd1e8a016c12488390fd601cc0198031005e3dbc79a8c39073a08c431681c922e5258683a836f120e044c049896106fe37ec7a1805b049220e43f58073005600cc0188f571e660e74118862d05c2422c1235293867a26ca83ac90118d6259619c8b7092032594480890720ea50a41b39292a8530d34585507586de41d4949c113012637f4acc8f44a0eb044c049837f1bf656647a14c4ba19255340f781cb15a527461c18f6092cb240457c8339158101f603e8961833654ba480c90720ea25842a783052c922594aae88b10b965a245d48489227638441d7872b02be47543f089010eae192c6254965860a59240c1896516ee200465649658a9e0c1483a89650f8a25d61b38f7906fe3d824b2c8b9101247540af85ad0ab6) (q (ReplayFast.packedGroup 6 0x56e228ec1ef03e215d428e5617895a51e2b07c49b0b9256e445a54f1a19244543cd879d0aea53c29bcc6b526f122661ed8898abff22d42e453d78c42013c1235157a2ae0692771c3a1073a1192721ce4302423b8a8e1c76f27ad334e0228c589417133c8e147e18fc2282c66947e189561f82af9c8bd10464fa42b49216abb718a422f55b991224324075926383e207bc2909262ab67060c0f855ad8e920dd4acc964a9663153c5985579860a2bfaab7c30516153efe1498fbe9b27364c0c1854f0e7e553cb1c556b898655aa9efc56327be070aab0c36727de096417b826105820b943109560a72f13cc9cb4e2f83060c14717555d859604aaaa8c1b104c1550625885ca95272a4c24d8ccca993532454984b119a554fe32886f8aa5b12b42498a96aa530c3c17e552187da04a2a85c5ed0bfe1ce2a7bc07f2c35532625684ab1535522e18794d2a8531a9c266845ea7cf13d439c53db85c654d29ccc08121394de608084bd26af108c241534b8d621e42215c18308554d1e2cc8500a34716ec8d153038776142a978c4232a41459e256806f22cd4af60759304a53301b485f51018a9e19447a284ab1172596c880528f809e096291cc1072af1440e881849b260544d60759134a39f0b3cad9519d84820ada8bac2cf2a81457689383f8a2b701bc94c5135a606440e2908474a1cf0b3c3805093884612dc99f4f4986de4652782c35d272934d624d859b0b8a22d4864889119b133b630290a322e9336620c8c4b81d64d5a1d8c3b108bd197632e840e9703057c4794b2585c6057258dd51b1901282e2558f48940f1cac83e490d8ca2542a479c59d2126526a453c7692af51f8624c8ccc8c9f193c05b808f1896585a3d5c3db0a851ea635d92f12141193eb3c80b687731294ab7416785c24af205bc64f016e2bea0a2c367060102de05b85af251e193c0a292272166134c8ad8e230a5605dc6398c7902d23c0c63e8495247231da0a2d28f016e193c0b383b902ee31e40b48f0918f61f1487787a909aa31cc04981448a0b05a428243b982ce4a3c05b864f077231ec3d4c5570306072c2db90ef116a576c64090c91122445439f81eb01ca572c35a87970ada15c44549509079241cc63b43b998e6271c4e592c682cf02dc2d7928f0c9e059c1dc817718f231ec3a481691e121ecc2d083e30ed2155c87791d9116e0d1c63e865b0f6219442828f050e5618fcaeb87908773193c94780b702ce1ea463d876922ba1ad43a4896106d647442d790ef116e22ec4e389cb18fa204c474865109561bfc36d912521ce1cdc1dc8c1b0a22057c42b47a98c9e31ec3a4864f251e02dc0b387690aae060c0e590ef23b222d445c83470f56432443e87b118fa07ac88186d70ca212ac0728c7726960b020b3c0b70c9e4a3c0b38c73099e024c63c814521de31ea0a2c1690b42060c0e588b5116e432440981eb028a07920b3c0b70c9e31cc2678e1127b64b1c012c015004a05ca05bc64f016e16a491390b302ce2c745928b1b094219443d48b270fc22c7c2638e232bfd1f8639f85530ca2128420c83cb0d76243493a92e9112a1a2c3af8889239d1ea62d490b31636489c592865109421da43da917d2892175c2968b21098e1ea48c28b1f0d6a1cac20c83cb0f121a2c93a41678c9e31d4327928f016e489c2d490b32576059c6398557030616dc63e84a10ca21f8439f934702ee31e463b816927311f862508ced074a494c69a84c719cd059e3278c7502ce02dc95d864f1c46131c63b85b70c9e489c0c1855718fa320439f934682cf02dc2d490b30c9e31ca079c1012b9502de3278afb251e193c0b380f3016e31ec2ab928f0c9e43bc45b865b18f205a45488c74816f193c63d928f02ce03cc2ab81830396193c08990ef116a22dc864881303d60394639809327ce1f1405b8e03034244d2079c64f18f603cc2d681830396193c87791d9116a22dc1a390c9222a22040f580e52bb6320463a876f0e7e127c16095cb04da1ad460d87972622030463b933d0daa1b1634587c50f1d03ce3278c7b0b5a13c40c181cb0c9e43bc8ec88b5068e43240f580e52bb631cc3b780930ab64f9c3e28d8b01e60b040a1826d083b4fcc07041a9a0a203820b3c55703064a3c0e5864f02ce06a420e8cdb19d205a41d28a9111c2227c45380b321921f840f594f70349107632785570ed2072c0c190ef116a43240f580e51172202445b8813083a05a466c849f2af61ad436f931119bd06a63278c7b0aae060c0e5864f21de476445a88b711720d1c8648813101207ac0728c75138e272c3628c7d0352127c404887d111216b40af8b8103424aa48ce46c58ed21ecca2186c4883b060c0d4c1a500da44d20b3d379251d02de87788b9101222dc440859d100223cc0d48cd919d6281c505816702c2016425280730fca1f9c3e3886d016e107421d843f0c220eaa9bcc64f26f231ec0c181cb21de22d445b90c9102607ac0728c73012644d40b48c78a6f3193c63d864f0306072c87791d9116a0d1c86481eb01ca31cc049937906060b040a1947304b144d689a949aa6f346ec2ad85ad0ed2060c479815f227a271c4e58b28a6b31cac9c347ab8f661da43a487ab068e476463d534ba3c201b40a1953f01aa09ea963c5af099e024c89d83af0e6a103c33092c727054d1e250890d0d7610641e5889525d2) (ReplayFast.packedGroup 6 0x1944257806f10fe462ab9cc2170c9d5cde108972a90cb01bc18284af0ca20e14432887d10125cd6b54918aae67084487d548b8322522ab98c34d29e15cbe41289171042225c07586bb25815cb62af84bf273e4cfa931c893103a498a9b6c61907564db411e51b5869a53c48da5719ae322a42a17c053285d5cae07e9480ae53089c111818d25655c9e1e5849708e9576eaed938c8633153c2498319290e224444b88b5122617142b392a08633153c39f85710aca0c62b92c59d01765c8e16596feae4316bc35894e6ae3f05a428140b7844202dab8ec34d23b15c6e02c818503495c6644f8891265d41c60c181cb069a41c29dcc20f071914162d0850481d34ee40745375817a1f5c3fa9374a767084c9d957178b5a593ab8ac01901b55c4e2ac85a50ba617443e0821cae2316840b481e4ae1f1f042eb570d892e4a72b85c21323015c262d180bd2c054aa6954815f034606943a9819eae0f16b42ca570583b606341048200ab2b56542b892a0ae0706341b692b2ae0301b484e56ffa8b61722b7ec7d71021242e0c1830512155bee07e9518adf3424c15f908eadef14f420656f58b22160426783b301a6118292dc5af0d62496aa1dc45128755b3e0c696ceade708d417b56998c1a5a62b04c1db0eea0dc419851c5869a060cb044fe388324714238479d8e7e1e7270bcfe307da385ab78c5ab075e117ab77c379021e1ec42c78593090e14fc10355138f6a544a84dc0952135482690485c681c7435433e80e304f55bb608082c8add704540d256e982be212ab73c0a301b55b9611a8233066910e621c86e507e55b8e0c681feadc30b2c49a47f19cb204546fd40c78fe2031ab29d6530b295b7e05e8e44aa3b158410b951cace31cfcb389572adbb0204045958780520b84ac356db893a5a22b6cc5af0d6241f20ddc20d0bb106be0dd81af0a85540e0c6820d2a05147e28f8796a31b1cfc2e1435b86b64632b20c5a72c815b5e1859570a8b31f04add47c38f862692032c19906ba082ca2c820500ca14b417f56d5812a104ab68c1db2da1334e12d8cd304c14a5694a8604ada71cacb3f56d186da422a9abc4b926ad5b3e10685612d36019410056cd8d761264aedd6a111694a062a792812a1947ee8fd879911694e2e9c587b08fa7134435387bd0b521e3c3c587d30b1e576a482c9052d1951062d289052b49033e06780d700514dfe0cc9160a3bf1234a2091df116945861009161040d0e5e1cb937eace70d5c13d50e5867259ca439d0e510e5564eac98511227a116c2ad92eaad97187c1e2409f8cde027a219c43307d60ea22ecc5610bb15b2613e86b2ad8f1aac233546182323962733d46105460a3c733484190762104127800704d540b6a1d943908193dde8168f770b9e40c2b62c4d90abe1742b61c2172925462e2aa918aaa3f158c13f802901021032a28c1d703fd3366087822729011f5e44890c903963362392c4c728a105b6247951e82a3054427f872502da1f5c399405d80ba01d2b60c3d70821412637686f320911ea624787a8ad7f1aecb5056bd8b32166c2ce8ba0a50b072c94285c8ad7723cc28b8e278396389ca4d56b98b3a526c40988b70b91448e0e5854f0b3a448ab5bc54f250d5ad610890b2ad67129c05f947b91da516ea2d812a9c6318341f680010fda0ea2133c26721d6200a1b2c3652319170e2a786510b8638c43aa4065838a0704032804328f55ac680b875320415abeb5790170dd64042b57c6ef0dda40faaacc55d02e25562b56c059005a04540394f3f8c1a08ac1d4886d106939a679f8e68ac530dc40ed87750b7a58a2b55d50727155aa628b852107ed41de0ed877520ed067e2aa8521033e0fdab27c55b2c9d1a16342827aad4f35e46bd85948f5f126c3d756a5ad464464a8656a38a9e172ab50c891222a4b02b4fc557060a1d624e6c15f13995a7604c80c29e7f0a4c14f829d1d3939a679f829b054639a279fcfab053239ca77ecf3f1dfa13fc79b567f8ed216a43da878c989722448648c4a91db166c25385c8917b23944768891117a17242e585650a2611ba8efc5b30b364ce28e2d1df2389055e0ab8172acab0254876451986f6193a235c51908d621da960c47508e6147c960545181fe5144108857d0b02120429f81feac77126cb4488b52caa59fa3cfc1f103de148429185730aea11dc8c7879ea6ab106424880eb0b4602f40e581eb2c76207441088810ff64d52b4dc18d041a0812b4cc3ed07515a5e153958aad2b05a461c5693842a5472b48c59d0b8d5a3e0af81a1255114761a6851caadb05fc29f956ca3f707543b291fb0b95147688a90c90a395a2644890c9226959fe2e485cb2cb71594b2d5679869a59d624d8569ab7222d42b4547f8106549aa3ec0932a5d44ae3da912aa8a30844a3f447d8b2211f29edc1dd27b54d1e2a29346a63b1d1498e4d018a9e3402548c54715214d0e2a99342a6cf123c9b3531f893a4c7a893c11d224d507e2d0947ca67713c4a2852f7892e507a929c553267521ee245887a99ff123c92947af896212b467f40e9a5ee1eba073c0e701d11e660ea911521921d943cc560f869a1aeca78456981d6126cb0785cb0ad2159428981ef25aa5652b2dc5172c7559562b485c8ac7703acb3a8472a20703ac24d960f0b920d1c45a87b12192224435a91029c6f0d3471b56398936))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c42f4c498b5a44ca623c5a70ba11a960c192e28d371a9434d4c418b52174261fc7490f890cb639390d92052009c1964c35882e1ad4ab34c31a63e4782617c1171bbd30b61e583a5083259f48f8847097a7223421d4bc98eca4a8488c9444934b1aec7cb499f8b5e468a47fc4990d76576a406c63704cd0fd61b79512872716a43de839287a71ed4ac24393a3d214b4365407780ee4aec61541a3a7de0b1203bcc29188e01dc1828c4c80ef313403b8b5518921cfc623899f06f60ce41c9836707a62f4c0d1821d14d238944d243d386f61ef48f3974902ee3c841a68bc687272f2461f8c2c83470d9c60e873f22f223d444891150206308408082c90d6a5cc45e341038796125435d9419256901de62383732e6e040c03b8a6882070c0c1828c1b0f82084c1c9407780ee306c3e0821306163db203bd73706e62d54624873f188e267c03b83d30ede52148d681db0206307407285a90b7201bc71283f518420f2c406974902ee068c6b288050b2a2244995480d8b5213c42ac8c41184d0fd624b8c2087a70ce439f8c2d1c4a484c1e98497094630c4617810f25110f4e616806f0aae30d432593a118620f2c406969f0e5623fc0d1880b216a0fd41d194fd07a61344a1348ff82be05a44258c32901b23f447f90b5101a0fd40d183a302be05a4a6a8c32986b01bc627954a80ef311c5aa833918921cfc3de8077185a30d4712c06f0ca212bc8bc8c4f91fa23fc85a880d2e6901de3de8c49188e521460e807705a2309a03bcc270aae19442578077184131365358c1a98932d541f189a5238e157c62385a91892306c3e0974b043641fc2e88183097e309c5348c1f26aa3082624c33918920d34626441d828e09dc20e4c4d988e0f8c4d291c70e7e16a46138c19178e0844a4291ad14d2308407282d10d761274b5088f511ca5a7cb0a86fc9893311c1f189a506720c148e3873f0aae309c60c876f1892057cba4884b0e564afc85c8bc705a208445344c49867230641b383050aae5d1c5e38211290a46b40ed8a6918420cc416886bb057a3ff2623c99f15c931062dc859522d6541cb0282c294d71f0478249b78f7a45aa4d8c2e3065d267e614899f13610f4e06f8c2d185e29ac1e98c3293631cfc10c8b55183631044d8834d022615842d48c270f7a45ac2e880df136e13141b38c1925de3082622c0bd183d267e4d88b550432306c620834d022615843cf8339133e3064610836716f6037c4dbd3fd183d267e10c8c1b188226c45aa82d106721e7c371830f069a16a460c8c21133e268c1b3948b05ee14f43a2874b05c626dc6228c1d095e311c2e78f54988f0d3481590692bae41f2622c5612616025425f840d21da01449c186d9272526de2b0864b0ca2269460e85cf2da926c63ca89b1178d0e0675683811d4526c6187819123da08341b987bd134a20fca4096f305fe043cb67874b0bf626dcae089b513621b843288f8c988354745344bd397a62d7c6228c3f839657e261ec73f060a464c3ce4bcd8b22117a5e5c74505ca0bea5b1c55d2d252d86186948296b75cc48844b59831a08248a7479f893a1e7a536c49126e92696536883f13492d5e07582d126aa14847f1479f869a1e7a59fc887087d2bae35d8a6f25692ba607e81fe94df5454af4890e94db29bc5ac8a6d21ca30b2536ca6d187a2cfc6248ae9188a29bc62389a515d61cfcb9c8bcb1c4a540c392834701ca05b461f4aeb987a31145758b5894db2cfc6248ae9188a29bc60d8b59134a15842d394890ba629b424484b9187e0ce4616914d1796072c1a680eb2e5e07ba59fcdcb13492ba64d28561240529be10c89a48f3f1aecb9780eb0f3d26965378ae9188a2cfc3de89a4967f29bc61e8ae9188a2d6491387bd230e29b2574ca6f15d2310460d8b3f14da0b445ab8bcb16b631244858c4696b729bc5748b571796310460d8b3f14da0b446238e2f20ea30b25abd12b1882306c5378b3f14da2ba46248c4705a20c1490890fb18592cfe5378c41188e193c5e58b5914de310460d96fb23fd2bae2178c1b14da037cb4a4a6f9882306c90f93b114de2bac55f85a92166037cb4a8a3e83e3060c075834d2e5e07c2537d3b1243e157c62085a9216645f406f8c1b167e2d6c5378c4d189e0b4419c890b185e43ec5e64b3f98365d5c5278b6116c60b44182921112162d5c87d8b3eaeaf29a460d9695817a0b4472c53b1a38e309a8c0c34d2d2931069d88ae916b246043e08559188205a40bb8f08a5ef060c9aa456fa5ee14942b79372adfb15bc29252e783965bf48d451698aaa45a28e2c3cb2389462e07584970796060c973918aaeab02f471d5753a8563162971c55500de4b8aba8c34724615d3e1829694ab4b005401295a4a79713dc9e541c7838e0cd2004c5af00114b6602192d8a26344c48c4569980665a62ba6c08f044521ee1d2887aad2b072c2a5969491ab008c01381e1272d0ede2ad9133227a0edc46a574b8b52261c1098bc6a76b086c9da45d9842e1762ba4c16918455d1e0e58c38a3cf51248f389028d2f16b43b48696ae8b0f2c7f1574388a2495241ec04d1079221644286c0ae831574899573f851e0a6c7a54f8b808e4daa5d0cf8b17413e4e41b822a9f1702fc5424f6b9f263dac7c5573dae765cf414c82811cad5cf6b9d8f4b051a3962b9dc27d01bd21fe0c18557060a) (ReplayFast.packedGroup 6 0x8c00e8111126603ac77482cf207d13f61c485fb0bea4e5c1ad86e1012e079c4f589d90046007427e84d1042a044416444d18a9e24f44aa89592d221aec24c88b509a25a8227ec54f06b606740c184fd21a21becb4888b5112244544f989d30206279a37dd5c10b6651c44bf898512e21aec39f83cb21f2375c29244fd802e009c011801d09fa25fc4c280790d76126426895da89fb060cb5b84d181ca572a04bc9eb09fa276400b85fb004e17d44c789972526412c4fe896b25f616a4a0e89fb02ea1bec26889f50426261c04b88d513fd025e2d48987002e251c01187c3244e025c4fc44d18df64a4c27e904b128e25ac4cb89fd283a27ec0b48017004e05d44c7839d1e123c94108892909a2471c4fb492993d6412c27e89d9131e4a4c4cb89fd25f6280439f894712d650744fd81690b420c148cb872b0df6005c0138175073a17ec2fa89ff0dc21aec81c46fba52613f4825894712d6265c4fe941d13f605a400b802702ea27644c792fb140217ec2fa87bd13fe1b8435d8f0704221bec24e8928a097265c4ef898f03b6461a81cd04b262240e29d4c49523be125c49884d112694a4e4c793972296265c4c79397228e283c4bd96d1252543e644a89110205265e4c78997132643e2723c5671c8d43e69cb81db276e4e5c1ac837b13b2005c1d084f3004617b49ba95051d4e5af406d93a921f246b407296d1000a091c7348785124e50cc05f80bb12e550cea1996fea753126c2468930a4ff05a493f4997931e265c9cbc4fd13854dd62d68ea6932f265c75351e381ca478a4cbc99713b2165c4e589d503b612341b491ad01ca422c84a944f13465c8c493531189fe3cba8f1c2cb2d65478624d972491ab1b8446a51df8922122c49749f793ee0e944fc51878b720e8427985a9286d45360e581eea2130cf403b503fad0e26ca7fec49d2e5d3cb6b9f8f5c8df71bec7974f298d763ca2771d6a12bfd38e6048909c9aa315349978891230d15a61a6856899ff1c1c3828ebb022e4042575c8c10ffa04a24dad7292a3120068ec818306fa20024cdc0d50d624f3a4cbc3a109e654123ddc06f2bc5025e06d809689fb27ac9ba89d92bca13f43dd897f0932265c45a96a2932f44544a7836113091eee9ba836113b213f43dd859d0a9e12642e288b5222a253c4f949958ac60e741cf80950819253e3b292d08f7713f49ba95e5129e1eec4cb899384160d8c4abc30d0719253eaf2937513b213f43dd899706ca28ec3b281d10a9e170400b802312aa43bc45b881303324ea4a758935067626d44a78a2509ca036c8ef80bd1aa1253e4aa839d074216bc358845f1dc6139c05990d12e2228ba3ddd1fd06c228ea27ec9df26ea0864af284fd12fe4dd418989d9002e17ec01385f512aa50743e087bb145e05d437081692a2a3cba27ec9d926ea13f4af28219129e17ec2fa91e10dc2255c51887c10e7e1aecaaa8f97042626524abd37512a30864a0e494fa83a254227ed5e92bca4dd44ec84fd1c711bee2e78f2889fb074400b84f9004e57a40ba95e526ea0c4c4ec85fb0bea1f043dd86e109fa23542af907f2e16253c37d899291ab570446a816912b2255c98848d59e5a3cbc32886bb144113f618987bb002e13e4013817509fa10642478aeb11aa33fc4ac47bb8b5216e43dd939691ab16a42dc83130abe26ecb8588d513361d7c3b4910912b138e600b84f9004e05d427e85b9062624f42d487c11c7225cc81f855f13765c2c48d914d12ba23543af8ffca07f0e74ae0897128e2478a71cc93d002e007483f95c112e251c424a903f09a638e448d44fd873a167c2d089730f8241fcae094711e5a13f481b55e984324dd2575c5b30eca2baa4cdd397133557962f19374a1a3156c780c5ad073a005c01381730a15391e2b292e89bff0c341ae9482812f005c00e8097073a009c011944902ea391c4b8807912360e940378dfe9c8f391c54290d11435391e1ce81691e02391c1d280bd125d1bee4b986fb145154564f386bb13e53e767eb82931f39544e3e289a4aa0f24d44dd8a32a9eb0b441c254eb8936126449a52e584120634972543d9472464c64d5427a87e4c54997473d8e7a28b29bad37512cd3bce0758ef2a5cb0de497253118d76411a21cc499271a22e443e88b7110216642a683cb08320e9421c9310a3c316e418985a90ed21ed48f0541d873a005c013817329a938e604b806f1c71506644090909f1b3e3476a86bb27fb03ac49d53b1873a240c81a83a512f14e5e3b488d489a30e7400b83a1004613429bac33913954cae26a80d52d8d4c7e2ae943ca5c70824b95521384225982901c4dd0422388a8ffd4d518be53f28f8c5c1044147866f988d4a3270e7400b83a10046169c265846108be1ac406c4c31893a154c32883cb186113462d384d108be464c23051bf873a240ca6d8eaea3271aac06c50998a8a42628c3c8b52b19399ea758e66a29f277c4939675131d45360ea81d112b944660759754a21310640ea85b30b3e46fc7fe881d25da24ea67fc985146228ec67f8a209ffb060caf24fe3a9de537a48ec91d1f1d3c863b286bb0f353a9e3b78ea682fb13440be4ea78b7e076c9cb4e2f8ede0e7400b85ff004e17b43e0878d02e6535439c4e27841e5caa6efc1cb283a4d926b2c15f1c4d0a2e7358e8305163a9a627d45b0b8931362c094f48f9f)) (q (ReplayFast.packedGroup 6 0x1eb20bec0d50d56135499587190812051a05cc5a1017205ac0f24097a72e13440f78569012e25b44a3895e812f4e5c4ec89eb012e13440f7817d0ad2246448f89a3128f1efc3b786a9189a26ba48fd4ed141e306c502854f08321234ac688b51122247c49ac26d06ce575248fd3132245246604b81cb0ad205f40f784d1272e079c4f589d9073a0e84011801d02222464507892d0446253460d854f0b3a03ac24d8ed11da616bca6f94292e42171438a80b31406230476a87fd2a41246604b81cb0ad213449cb89eb13b2005c01191c301b624d42a7891f1a6a24644d6491f9232247a49ac01700464e5c26891c301b615a40be89b312331aa49e7456982fa07bc2689397012e079c4f589d90046007413e85690222251c0e594ef1fc625343df89351232249a4a6ca0f140a24b42a78d34928f251c4b691c312e5251e2b4827d002e008c21780dd12da1efc48d80eb017e39122b4c96729da27541ce912f0ad11cf672682931c9115a62b4848d091628722b4c0c10396079c1ce85690f7e193c5078a030442153c93b88dd141a057c98f4569818209f4a7781cb29da0e744e585690b5a34044a68947145a1cf44708e5d02d208544a949478182168c20c958d116e22044a3843e929b030450e8a1b17a2251e14d8ea28ad303042d184190ede1e3c345843f110222dc2b48a1d0a9e56322b4c5532b1a277a0bec1ef09a24e5c4ec85a90f7a05f48e3892f00ee53bc2b4919909ba25b45028a030182122c8df4569812e079c9cb84d1125e01dc8e3817d0ede1ef42d481ef13b2008c00e81110ad225b44b9821922a6477c3c7941d0e561a2c9264569925e53bc03b817d0f7a24d42b4891981d639122b4c5a9123224b20f7c4d1272e025c4ec856903de24ee4979108926b02eca7c492f8b521dbc9df489b8b521bee2eb8c410ac208720f7c7bd238e05f44b98971091607bc48d84dd276107be8c381c901d64d8444d882503de495c1a689848ad34e5c4ec89eb012e13442b489df13e61bec3548967067a268a37dc34d166259242a7876f0df6165c2e388b512535cc48f2851c8df70d3439f81e70f221cac3ac87550606192c8a794c7128915a69cb91d109a34e5c2b4835b0df6025c26889eb0c9e276449396210d6a58ec4ef45698df6134404b81e713d627642fd80230bea0074370892906f61f1432781110ad23b644d293fc8ad328cc51d893529d615a2494c4d1272e24a446a8a10925317ec2fa86e10df613444ec89292a26285a494d39709a223561ab8c428df713449cb89d90bf617d42d486fb0dc22354494892f12da26143e089a4925f4e5c04b81e713d62764011801d125e086450b86bb0c9e044449680eb1dad24be2d48017004e50740ba8e2f142e252c50686bb02d23c1a494c5a91422246610c8e2e91ab025c4f589d911aa0dec4bf89850c9e1e7c48d48d5a72e025c0f389eb13b2008c00e88d514760d3428c8111126a03ac1b38ece91ab025c1bd85fb0bea1b842e0939703ce27ac4ec801700460074327811111aa157c8c985d301b6122448c893b223250f248cc6bb069a0d9c7bb48d586f6193cae08f8d0ca228843cf892e8df7134483a939689fb14b487b44d1a72e13f42688df70f6a277a268c6fb09fa13449cb809703ce27ac4ec8023003a23545198a3b230e0d340e489290b9e246450f95f912aa085c08893a9126a03ac1b38ef0925323549cb84fd146625fc8c381c90df627ac51d85a9012e24a450f95f912aa5b0c2b08c41067a138cb908076925325fc519809703ce276400b8023003a41fc4dd9507144a036c08880eb2dbd23562fd85f50dc21bec27e84d1272e025c4f589d911aa1aec51c8985125212242e7894720fe26ec5148b571275251e04b81e713d627641ce8023003a57045108651206e251c088893b01d63bda4a3d73909a65074a6c492993b227ac04b939709a213f437d85fb0bea1b8446a86bb147226140f38017004e2464ae08a21092a19444949739283a25640ba8a3102d23c9a494c09703ce2764011801d02223bcc49d48d583ce24a451c8985128e173c46a89191441251e0f3894720fe26ec48c8a29127612245ab4947ab82433c51049298e7e0d343cf927d122a208c4948367206124a639f81e70f8a173c8c388d5039207b490b85210f5224644a6892f2912286237dc4fd09a24e5c04b81e713d627642fd85f51422283c92b8a170dc21aec37d85cf11aa280c48cc9bb132a087246ac3e3092a1944ae0903c8df7284437d8a032b82433a37dc96d002e008c83f89bb140a036c49680bd1d8d13f604b84d10b82079c27e91f10f8a4e5c3a4948a89fb13449cb8df70b82025c0f3822323e24e5c2fd85f50dc20d9c00b85ed061e023c12c957d048d13469cb809703ce27ac4ec85fb004617d400e835b0dc213f437d88d509a20444ae544d1842a0d6c2688d93068e4e5246ad39706b627ca3e1c0bb02551bee27e85fb0bea4e5c1ad86e10ede025c3e186fb147216a410c821b130a1e34a0e895912761cac0c08a308f8728cc2d4821904361e34a0e895512fe24d43958181145d1bee04b81e713b2005c0138023003a1aec4ef82190436507408881751df63cbc0758919123605a454244fd87161f042fd85f5272e0d6c370839d073e13f451c8a330df6572caad81370272103485f46fb93b21aec9cb809703ce) (q (ReplayFast.packedGroup 6 0x94c1288daf1a620484016803e830b14cc29a830305f9017e299853500be34c417e80151b1a2bd46d88da304a636bc6cf86f30c12194c02d8637293248f202fcda3002a363457a8db1053609546d786f300be369c1c18d9f018718dc16a405f802a09446c6404389e213dc480403f80b600546c684f1247a20e43f5807307c60fb48708daa802b00540218d60802b00546ad803b018636bc3038827106e52746cf40158076030c6d7860f002a0fbc02f8da7046e14c4293881b049235bc0dc8da30c0e20c445582ad00824b6c1f194471b3e52bc01f823f1b661b8c0c293c8849300ec1248606849f011c6fe42499b3e030c6d78637002a011c41888ab104e20dc1f7823709e2368ca528d5b04920f141f18405047e1bdc6d642498bde189445682b0847f183c31b86548087005402186c08187005402f82571b4d00566d18d3100620fbc13e8607105221141248dad024e00546d986ef05ad005669882491b5a00c43038831115600546d7860f0dee0fc432a86371b3d005669882491b5a049c0188607105e1fac278863f018641dc00a8d9f00b601cc1f183eb2d9636aa061cd31049236b409380310c0e20a4422882f0fd61fbc06183ef04fa08dc27885310a4e36c415884330dea36ac16c861f009a08fc1bd83c52596067406a82271add092669880310c0e209c41b824f1ab601641248d9e849f34c423b84b31b5e13ac38583e3018611ec12784e688ef34c40188607105e1fac25a8d47024211da25acd310062181c41787eb1fb6356c0618135096a36bc01f84eb0e164f22275cd310062181c41388370f4d00fe1f7827d007d12d601886070bbe209a259c3ef046e194c62e82b0849f04e46b740c3818634c201fc42f08a200fc6d541858b9e36da061cda30cda00c43038831115620bc44e87eb0fe6209c41b85c107de09f4695858909d613c42bd85271b5a174409381851b5e12cc1f183eb1b56187cb6583bf009a10bc2318d470e1e575c061862f000e093c6cf44b3824e00c4303882f0fd611de039805b1b3d061609380310c1e1bdc1f88fdb0caa19642598073000212d431886350c66155c20c81850a4a225423b466d8cda36da62ec4f107c60fb46d5844f2c39181e1f7827d209e185c3078db50c0e36ba3d3cdb32942367a336c5cf1add194e278904a8c7b0fb4783460789ea13c47f145e596e605a465445df9f26367a1f7cda30526017c6d3830b18360dfc6d48db70b1615ec2f28db30f4e0fbc3c8807729950fbe1498db700be369c3038daf0616306c1bf8da90bca36cc3d3860f047620c445587db0e5636cc6d3830b1b6e1e0403b8db10f8a1bcc34786950e1a177c3368dad0caa194c1f7849f280e31722f2c6071b5e183c149805f1b4e0c2c60d837f047620c445587db104e08a437686312962194c2a986311b6e162c278857b18462684613863d1b6a1cb43a680770bca1e443d986a7184a19c46158c1f093e53ca31ec7810c7636c2303c2931b6e017c6d384f509e2367c12b830b1a62306c018837f1b5242646d994a1106a20a4827863d0c0e1ce46da50998e121e9c03b87c480bf017c6cf507789ea13cc30d9380a0970f8c1f683f11b56598c6d64fdb80b2046c039423f89e20134b65974307c636b4093800080bf08fc41388372096200c124863900be36cc15f8d5a847f08fc2788fdaa0970c0c299903f8a6a0bfa7edc6190c2636ac6d888491a8e0a7401b423f847e00ac018803b1a623584360c6c11add22b602084f309ee0284b3446c189e213dc0d881748a53149c294446988d219ac31c94a9115a1b02745cfdb207e0a6c1408e8aa07f0a647edcfdb05460a3c7404fdb9d3a0a347ed4cf9895a12c467c4cf799ee12a42528aa099ef2a742588cf69c570e14715879aa07b325c64584a3151140e625484a114fd40c629e82fc9fc7187439c48d78fa2235a116c24921d608b2192c32529d11e4e3a287929f1b54dc74b4f4983b64dea3e1c2cf0f853d161f683aa9e7f1824318863b256e195228dc7751e9111ae28d846a9e4b0dc483b4f0780663cfa718c0331c613bce2ce92849de30d248fd49558a9e4d3a2aac55522cd00fe01f89549db3151493f4ed780fe54c276ac03f26d93b462a5971e9d9f1564a2044338c2210ca14ac2952921286e2cd9098850b13dc50d409f850a027a4b0c135287514162a585048eef1ddc4b04e5d833651fa724d4fb012d11f62c4847c816302c4b024e2fa432025a6fbd4e5012d375e2a9915a9b270c2c9c24b31ade643ca1dac5ad07692ac62be95648fab16a43ea4a79893a4af251dc54914f128c61b382c2945f095ca9c4a2d8922554a514c59b29c528862549174943b12a48e74a1b8a6a54aa005c59f0015285e2a68f44940315448ea49ff80f644824b0c74512c105163a5814493f716a49df49f98b4a57d24fbc5ad2b9127663cb918f2e4d26ee12d81b904b926ce253947a935b1b6434449a5ab520bfa4cbc041269125ae585816916ed257e3bb931c92b3183c01d93d106391a4e3f788d90d25255630c93d30479254e026884908b64fdc9b5494d993232d42548a8a928f16ac981491f8b7e165429a82009233123455842979d3239bc14b8eb88f430664ade42d585aa43d44014569a2fe15048a044d186b203fc9f044098dbe5bba074c3790dbe043c07496ef0f424e2a0f7c7690f66) (ReplayFast.packedGroup 6 0x14563cc88b52a82145c28a91ae993b4f549938204966f167443741c183822cdc64e52198afe163c2305209857a051a59bc36103822cdc4c98cad23fa2f8a59bc1c1166e327619c8c78966f070456ec5e306c232b42ce8add21de22d488a83130b821d94468835d195232ac95a92d10d6a4eb464e4b2b843e0e3256ecb33166e1d948fe8add06c62cd445888b5222a4ad496886b5275a2caa8fdc59d16422cdc9408b34838307045b751c3987639a20e0c1c118d108de186939a838308dc8e181c117c631e4a428b59150a46b407291fb2e4a126c64e51fbada2308a79ad55b05ee023c1719561251e586a643c08904b107068e182371926546c1b385c103821f14b90830f29160bdcaad8c870a7a1d2c1718a85011e586c85f817b00a248a20e0c3670322079c2e08f3504460c3c17b955b03820714171808902f53cd64cd830f2ab6023c12c8f3523e3013cb0d4c57867a315a8f7c33d1845477e06b82e0a38708dc64991c3228e2f8a8e1c30d06aa0d848e1919929062a14643ccab195a22c445d88e911821ff445a88912192153c6548c23096229e405d82cf0f863274479812f01ca108c0af806d211e4c6c64391278ca2449a8ebc04f2c8947561ab8b60a39f1334aef423796de31a411b85c12372170411b8221160643bc45a90c9239e58845f18cab0306072c32786df150a4dcc64e51cf98f232b4b8e8be2a37f1264b50518f8176001211bcb03192608dc634835f033216bc3b78ea703b643ecb45832f05ca463c1c582ff0e96419c8b987910c56187416b518f8ede16bc8a994630e7108de6348361195a1dbc2d7918f19562f8c87788b5222a22448648355251603944ed830b05ee572c16082e305ca0c9c11b8d932346321c0818c9ca3331ac4b6c93bd04da464e86082aea31f470c6544aef867a2bba8c3c0d5279d45fe06691eea2f714fc95944d1841e1342840c7bf2729219eaa0886729e915b63ba88448ad715b42b5484583b616fc1b892d7108a42028bad5fd261e42428b3c5a92e1d15ae2b592e8a2b70d3c7904a6f929e1064537514f8ac208340c681be9fc308947b04faf8b4e468a126c233046a09327d5c57d25e9132607f84c90daa0dcca00429186da1b54a00428b8aa24822144c2911fc20a2c1448fb29cef39dc14994669cef3ebc14c8e76836f15740db89049f3b3e741438faaa263562c62c878aa247003c00c80e0a2430a1c7094e4d9c9a37940d08e929fef5ac47fb51198ede0cca748ce97051a3f526a6ce911a9a3f7a748c28105323a4287ad07705853eae7ce82811f4d3e7e7cf8fa1850e0a4c7a54f9f9e660a0479845db9f42176c1408fb088ff0e7c1d0847f012d3e6687a8f9905020a6c7cf4f999f560a3c7cc50f585260a7caa350f3814a213c875c6850f1d43463df81cca19f452413d4db1814a36c284cc29d1e19425e2d6876b0e6a1e3283dc525003e00442d6940d0216156c9b548d198d2234465550778daa025c364504f8d525022825c1cb030644c4b884fe380425332719c5051c664a927edc5b32ba53a3e83d829905023a3a6d2c62b04a608c4a8593d9218223ec3c982fc9a9b0a3475146cd8b1e1b349064d499a9235341468da49a930a0414c8d489f37007c00980e09f2713c4b8346018c021d1401482e70e513d3e6128f4998562d5460c91fd178d3c1e993909e9bdf03f4b354db78aba36a26dac19105ee56f417f8159266936ce25083a5087936c602080e09b5f5cfc7a748d197c632b44688ca69b5b043c04b4dab8f7e2a226d4c5ad1b4f49046d342fb8322070c29682fa9b4f5d4c8994da382b6078261dc2591b4604ec0208c3a9b470964160813b132d1f8e009815b0fc5367e00f801301b1363600894529adf18ac9c4400b8832002a6b0c30b04c5356e093811b1c851d1e36d87472c3d13f627e917a9a8f12c49c890529a6312c4a2d90529a57169cb1f4c5d803e5192592c5af26952bae0c79398953f22e444488b70cb615349a383ed0ea91e9e575938c866b1dd419a46938c221a4c3d3490196ea0ce4637489d8dce1bbc7ae42a18a323022148c28b05220a847cd4895a0a234da422c5332d5520ce2d695d0905f06641b99328903753f484b884a8fa30dc47a447a78c2200e41d447738ee6047c0938dee8ee737ec08e8ecc8ee33d6470081211cbd1c2e2f394c28d8316bc231466d805a20ca32cc5ab2345194e2d4950e8c870b8447d8b248c6b16bc23044ef89de190c2a2854b167518ce54f8f888c631dc43b9912527e1181e255968f220117be2ac940c8bbf08cc161401b801e006a292c011255d13ae118862d21c248cc30244b58ab6318a259c61f0c3a44ca23bc20d292510ce0c6820d04010fbeb62821c878b066407e820685b3101494d42d78616096a11fc23309ea13cc11f4249846613d4279867d0c4e181211fc67d23ad08de299853505760bfa0c2c4f10a62149c6fe961d008e104a0bcc8270639030e0fd822080bf1f44401403f8b1615ec3c84015802a363427884f71202162c2c6803f06660cc417683551b3e017c6a38da31b4e0e0c6b081e316cd017e6d18da7070600546c68af51b620a6c02f82551b5e1bcc061405f802a36340258da31b4e0e0c27884f71a62017c0bc8d6103422bea02fc4f109ee14d4293817b038500fe27a84f705d6017c0c28da71b3e351c6d180151b1a)))) (q (q (ReplayFast.packedGroup 6 0x1f0c35d96a10fe944e619c8b18a24b16bc89c50f7834a048cb885089874a5842839c4b924d941562d382b508ca118c26590e09fc3076c1b690889e5f043cb814f2ba64e5c0a690c4d32c8d347e1b9937e9a3b04041604d1b9e563cbc3778f1e9a33076c1b691609953546c6544cc98a8e599a450c3cb09162282654d2bb1951303607286b51819331e39585049987169c660c4b9245d32a66548b0917d220046584cbf8b42462482a8ed0995b05a45844ca992020de41bd91b6994f1d241bb94dc98d30de462b93d5012e3c1a62bc3790812043c2a08204981b30348a04c558ed21ec2619d0f70d3e4642611d2d7181b0dc42a092b297e3065ca934b3f89222cfa5f1c33917b12ede36f809722492cd619c8a7a96270de464e4b03867231b207fc0ff20e52bbe2698c468f730ce458a443388ee160421944ef925e01da12fc47904be1ee456e825f08f213bc62a892f18ad13be56e825f08f213bc634892f15dd13be2778add16060ce46648add04be24ec23c4b0384be11e48e38add12760ce45f892932bf232fa277cadd04be3314611425f95ba097c581806506e64dfc19c81db198d097e56e8b351606019412f84ef23f646e458944ef960601948dc8add060a2c0c59a825f116222e444484ef08f201941b9937f0b02164c19e8339199230cc9c3872b0d521e4259acb03238211e2581c065176e31e45818b351a363034b8e8d20960701945db8c7917c62c0c653964919592ede95c847893b75b9c88c447999520a86150847918462b741b3830f05ee5bcca4589db0b5247bc1368bb5ab52464a4d9c08f042e063407e914f03fe050c0eb944c88f32b74150924d08f22ed454280bd05a2329c4d980e5177646b45f14bb5a5c62f8a23ccadd08f201940f3822305422ed41b3951b0f8a3de41a68cac976b0a849268479150a12a456e806503ce088c2178bb50f8a3e2441f84e8976b2a142548b57017a0b44217874906ea2ed44d980e52ad20ce466044798542493423c88d186ce023ca45830f0a5a0bdc12c91d72c3511e6a8d81e70b46234212fc339176e330a0e2d48b0a7a1204a45853d0dba1b6423c81910ede16a42b085b929160c3c76b85330e8a165430282e1048a022412f81c50b9e2f3a688c06d02be586a1d8c42321261b6436e96250c0a419c1d84cfb84da4ef4605c6b12325261e18794c6908b0dc44da42a1854232a21f7c3ef130d1e260ed876f06da5b942d48ea70f6a211428d86ad0f110a865818cab15ba0a846118c0b198b5b448844c0b98462b741508c0b150a0b4492b8cad12162f8a605ce4906ce0cf403b93bd04da5a2c17182c101f24fbca9e8241135130264cd910896673bfc78f85cf1e31179608793ff21050a8656e82a11a3e34645998065067233142f291b91815179687788b9101217942154bb7ada22eda150cb0319562b746118065249a0c1415090ef11821ff46048a85044e0b444339065068e03944da8fe10f8a43bc46087fd150a419407282d1094a0c144338347085e1d24ab484e51eb13026611909500ca08843278be285432b746118065249a0a84542822705a243ec604890b25ee3474b158d1098d30ce45894c558672331a611cadd17770ce46344bb7867a3152150d09505412ed619c8cc296bb06641e280fd00fa5bd4471488f9442223caf6456986e258242b482bd136929be3b285b514dd2b760328c789327123c9e14977895e43e443e897692f35bd417049778aae01bc93942a180ca33a468d8221054101964c98add12ee01945a5497795ba08dc4bb442988521a224bbcadd18460c341aa838d15ba0644186899304322ed49428c930b362edc2528c2306b62eec5dc854f0b8a22ec47488b7110222d444890c912ee25e410a8a8514f22eac67d8b5d059e5acc61aca212bda039461a4c2393262dfc5db899315ba08645da9285192612942cd8bb90a9e171445a911506c249da4c9cc2321a2264a611cadd1326451c6118be299f70d549894c23a50a4c7498f8add132632a46498a8511da129c45a87d7017a5ae40af830d06aa5bcc0c88cfb1846422c9de826d0b02464c4ed89a499f7324c54288ed117623a446087fd116e220425380bd0b82168c34682cf0f8657b48738a21087a04bc07284170c961ad41d1806d2abe4f7cab38cfaa63f264c8ea8adca63b2b7410c8ca6a627422c9de826d0b0226948c9d19320f94c46a1a82aea61f063c0e252d5a6c24b54998499395ba264c6348be3261e2b7410c91fd194d4c3e1b08caca6073a8c722811f1d754be60079714a5b73d647c192cb8de63e0259fc0bd0b4610643eb8b3e8fef4be43fb4add94d62b7210dc21b28b14a4e0e581d117e12b765b78b0325962b74185929295bb329c87788c10ffa2b7496581db250a324c9db8a85094e4b6a97ad56709c94b6e56e81db276e2a14b68837b21f646b400280e50f8632a2965c5e3194e2b749428c9319520d6c6568357094a43bc45b8881116a44542a88be31956060c943873f01ca0b04164826d0d6a308c3cb80c10d1a4cf295ec58f0b220cba95bc58f0f192b7656e8c68a55f0304af54add994e2b745b746cd821e5202004c4bb001251a4366529386c6469a947c58f0b2226ba942ca6b085e49369268ca693b31aec4ec527f8f824dc293bcbbb2ae62ee2926c1c116dd219e2a7886680cb0c344bc897700c9) (ReplayFast.packedGroup 6 0x500a7d7c5e722250a4608782909e8b18347a247d789221f5a4cbc39f249913f63da84fc826304c44cb43c586e60f12768c5a11da10a563078294971701945c54df58aba415223ec58308f9375e458805c9a1f154c9544d0bad165b720b3d68b02cd34162578dd696af123c5ab41518c2a0542617c47f27252ac62c48ab091071534a13486585a22192352c4970d491fc644187f1023630ba655c5a50ab20adc15780a52ca1316e1828ad68d934144b284699a1461b2434c4c5383ba4fbc1644c3980ba155c0e592bf069a1cacb748c388d8f14f43a286c68bdf077c2138cec838f16942f781dd032a071a1f0c1171be906be1f081ae939b414423047b386ea0bda3abc88914ee27343ab47aba48247fa318c3790c6112ce93889e880bb017465541f1896619a202ec90100ba33140f841c78b4a156427885b92c7a503c0e341f192021dbc02e83670f6616942ac84f103e241545f487ab16f65a2c8b8839d1c5e1e0489947ab8f660174a448559136e32d43d58a8b0f3e328a559c76f2d162ab62d284f10b7241fc1d7958f099648ac828951e83e301743d98559136e4aec1bd8aad043a388cb20848917d232e45848cb5151607c46514aad80ba240460487b2946b41bc8ad47b380ba1ecc1b985a509e216e4480948503b61dbc2ca89ad81620cc24c9c74908111ece4c9805d0b4a1ecc480836717d228d40c89109196a5a2c136832b0f562a2c4f582e50ede422c3cf8591194642b4831907d0e6e26b482f4a3597d224041b387b313260dec10e87ab151632d41a682d11ea91feea45853d0ede28ac16880bd09520d9c2ac87fb20ca04bc072806d1dae477cb0d4a2b82de4f6a4c9c05d2a3a28ac02e890106ce44241368b0917d232d464c87ab03060d349b28821112e0b04abe80e502021ad44c98ca2883b0d9c16080932c9a1072515c05d09ba1ef4481494789a6169427884231f5e57840ee917f2cda0b8249bd17d0f6a2bbc10e47ed8f7a479a3d9c05d221224bc48047ab80ba240492b8cb8899b05c40c88373193a06340b781b32b790eae35384cd25ae5bc202ec05d120107162dd874b0f55017602e87b306f60714089822306ce0c3c7a941c586ce2a2c0e2833d194630a4080964c838b32c42ce836707560cf464c81c518510eae8ca833d230e30a20e2d57d2c9a1ad4072874080bb28d42ce9295235a03941b481db0f6632ac79789371456251c02e8d0b094e5c948458c5280bb0da48d680e5252a28d43d98f2f1956167449b8a2b012e076c43893db105e00ac0ce81c50936172445a88b71182224444087fd155a02f420c95fd29c25c24094843f0c220eac3f6805c955b1ecc6558a350b3a24dc94a91ad01ca0da47978a2b128e3262515ca2b0b3a126c2e488b52d421ad42ef49479e5e025c8d681db0aba21c49ed8947105d24de7978097235a03945ac81db0aba24dc559887127b620bc4a38aad091a172445a889129c25c5c5524a358f662d6455b8a35146e46b4072836903b632ac2ae8f2f10e234549ed882f128e343c24885ad2116593c62d8d0505965d12158d3f328560ac296bc4271c220ebc266816f2a3d4a5665c91d1232941c620c90709957071465547b396124a543d98cb12e3a2fa23d9c7b319714ace0cc837b1a3149362f685ff24991ece95c91948d2f1ecc34b51959202071423c92b3232a0dec3e28367067a5a2c4f58c290b5a539cad4948aa32b4b5c48046318c62465296bc1c508f24acc1b785ad0aba06443a487772b32377c39b967b20f94ace4808b09252a4acc6588be92e3a32e2959d6210dbe025c3a48747038a11e42d68777067a30a4b2c823520c6377c39b907ca54b0c0c17b955b281d4a56480837b252a4a7611390faa52b425448051df82e2059a0e3c95f06ce05160a290a3038e18128bdd53d028d45c685582e11f5d423610b95dca0e3122c94e505582e2251a719c39d05c1377e5db961e995b12bc8b84ca98972108c1b6810f22f61202646c3a32c0527a60ed836d13d130b68a18bb693d35b94994494da1464a52438c16f02e24c9a3a0c48d278a4c542e4473180a6103a391c481012d176626e85d8858f151c2458c2c838b24046468ca90e620b1c884892f196a1e7c65182d113d227ac391834d0396044c27c8367211616443a0894d193202f486580e5038a42323a0c59104da1ac485591df20a91c8e398872316111cc648087312da22fa2398d109058d1c8e654834d039632342d081690302060c9528ddf103a207c409865b101202e476891690c2a0ea443888ef0e621c8c3a09070991b2a2c65482c70b4232b42b09489042e38cc8848901193224bc2d48cb523ba174c6468489098e0e94651960f0d76221ca1697189c6724045ac8be8995b32a416385a109f205dc656910912022c243b7973317d2072c1a69181254a38cc1c1881d0e56204c32d8b2516665c44768843519314a4e04b93ee96b7192cb2a451d8b664ce2163c90119520cf46588c2920b609b4b6888b517d22d6c28e83670d6a03941634ca9995232e2942c5810b26527a93bc74b05f949ceba6961aa4db03940bf9286a30f1aac8c3524da0ee0e849d38096a45f163410351e1867a2b9a35fd6d118491af635e86bf11952cbe5258b2f23c22bda8fdc04f056d47be06a925aa3af191c85251b782d22c1a8a0c49d2281462619c8c70a283)) (q (ReplayFast.packedGroup 6 0x154c85d83032de61b8ca45874b20ce41f48348ffa8fbf0a240e380251456331402e898b131e1f7c5ef89412616057c1b387fb102e46a47b7910892830a240128cc500ba28ac0e387df17be263c4c5873f0dc615642d28bdd2162154c3fd88fd0eaa1cac899913d00a24dac83e47df931e262c16886e30ede13c46fa8aad17ba42c4257917117c2040e35d86ff11ca224488a8102838f495c662802500ba0dec0e38a8d2e722faa0e3c025145606443bb9257051233142ac85a509e227bc4f981c70fda07143ef958f237624de25f87f98c0a1b6461747df804a495c14481c7193612a449b81cb13e627bc168805d0dc615642d28c8f259a154c3ef88890ff6522c40b873b2352483c3aa47df902a1fe48d48d1128ad071e012925713e627bc3b784f11bea071c8b88ca4838f009492b805d051227cc3b78a2b13de2ab464784af0dc64b3449b82d1079603ac19e87df038e01da49bd25710fd24d69b38be090ff33145f547bba5e65352144c0250f76471c0c885590b7213c49198777237616948ee958f0512279c4f186052212418c13a91732dce0aca3ddc7bb1276009402e837b07ea5ce454447bb851224ec2ac85a5022605141fa834d192e40f405e910906ce422c0ef96511d5a396c20ec5cf1d550fd649d8cc517cd051649d814485131dbc01282891c2244ec265907f02de26543c08aad2de216446b542898ab226dc1fa80251bea1dbc278805d051210741a689e713c6322c8b88ca10796125c075914d1042209444b89172b2910766628559136e2f9a1fac559136e0094a448a88851315644db8145a4ae32da034c56703c90096a0e85590b4a01741bd814507ea0fbc20e8305004a0a2419c8c3917b2262c0344289804a0dec2d2814507ea0fbc3da941d0ab246244f78069867a01dc03e836704da0a249de908b281e055c3c082b0804b107402e830500d20dec2d2814507ea0fbc3da80250ab2087443f865305a21fb439f8c3917be2f8405e87bb0a4a594472c47ed97d6326c5ab8ca4883b23e40a283f500d2009457f87ed09b22b5c02e837b0b4a0fbc3da8b0b069a1cfc2ac841d02db0394080816d16011fb656b837b043a29043298b57160101a61bd85a5028a0fd41f787b500d201745838be7196e0c1461c43f5828a00942ac85a500ba5ad41b483f5198a4bec8c4873f0672319453d82d1017a06641b985e518ce1eec292965127f639642e78ea28f7715642d2805d227a535439583a32d3e505cb844757934e0cc21fac06907033314581428986ce1dbcb2782e11362059a0a2c05d028a0c141c0828907ea0ce461c8bd887eb0a2495d918885130e0402e8289028a0c141fa87950e7e30e43f68e2522f2298c44490f9067a2f8403b8101085b09b41b382c087eb0e040a2806924ae01741828beb259a1d5c19e881f00ee24d4945438180ba0a240a28305198a0e0439f83392d0a38948bc8a7b11121c9487c8c668703331497d91888513051402e8305004a5694034941d0ab216941bd8c9719160a245f38c39196e1ed43b4917d0ba208742638ca107ea31b48968821112e4cbc35a95e6851301a45818069004a0514b998c8b192e41948568a89207a02f43dd4145804a01a42d2805d06d22b5c5838aff15fa12842a9865125762c2c144838115f21e6491f967110f25aa4395806d02890e061a6873f06ce4a94395875511ea5cc48f2954c8513017439f9179067a23d403b88f92e62071e13680ad86ce481a012d41d0ab2169427885b9015a41fc26591bb1c2244ec1d7922b0a4a006c01287350f02117c9f98029084a055414440ad815a01a42ac805d06f60e0449b842d060a555cab78b07148223e4328873f0aa62504a0e876f128e2c0487c88890eaa1cac0e3442d86f615641c08937015a01a4a0e805d085a1fb443f8a45067230e45ec90b117ce262c3b78757128e43e45f04a4586723024638487f94c630e4546442d815a2904884899b11f10e06056805d24260e041828a4087034bec02e85a500d202b4909838109e22a2453f8a8d0ca20ce43ab8a7b21f2076c3b791a315050e065248a4507024bec52543818e7e45e447a8889222a43e4a868a471952290a056d41d0ab2169427885b906f6044c056921f20fe132c8dd8e1122760ebc10e922b0a4a009439a878108be4fcc2129271051318141eb8641081502b608980690ab201741bd80ad043a24dcb208289060a316cab78381160d0a262ac837b022602b410e9641126e01a402e82890fda10b443f8e250e7e2faa3f6cbdd1872323a216cbe7231632821c0c79f160102b6034805d25f60da41828cc501590da666288f8851301a456b8b0716021e7c58540ada3121cfc19c8c631c4a31b2034c05d00d20c141bd87ed240615643de916b0b4a135c8329579148202f41b9838080d30dec3f685590b4a1ef4901916b09ae5074ad29065015a01a459a41458ab21694899881b21c6187c12e40ad86f61fb42ac85a50f7a480c8b584d7283a5694832806920de0dcc05e8ead06fe3a8a034c1992be215643de916b0b4a135c27885b903b61dbc49791ad06d21ddc2ca944300ee36a40568145016210b42f8867b05120bbc0348542a2274a0c88450ada5b23b3a837c33918c941962ac85a527e6036c29289f8a0bf12449734f3f8dca3cfa516c1cb1459054601e815095631644558505588fe) (q (ReplayFast.packedGroup 6 0x319c47c89c3137e15840c8830f050a1ea463280bd0952432c07287ad20d6421cb2a87f724451eb66328c63269a42223d4c5a90d6212e421183b11982117c06b90e12d96096a23bc181010e017419a86e3004a0a8488482d106720d343ae879f0b521ea423b836704da50849de82e51eaa55f48c98fff0b9e1b747fc90630952275223bc09713ae11dc58047a98a920d3439f85a90d625b6439590b906060d9c136919305ed0fd61579193056609044ed4335a2120ce40438181069a072c0f3802506f60cd45dd8c6d0f7a1f4c2f289fb11363194633875f091203ac7ed9262866b44240438181069a16a4012892f08f2279c4f1875d160e15840c8833519420d9c9de826d21160b942c681c507e90cd64978087004a1ea464b85a9167e1a2c19a47a9804a0da62d483688d9716842d18c928bcb1ef4262889a83034aec8c4818124ae2a320c0c1452212495c2d4802500ba27bc4f981812ade11de1b3826d08ed0da6358833586ce09b48c993bc8303495c4f989ef0dc60094150805d0ede021c0f385a903022c2c1b3856103224ef484582e50b1a0cd43f68c9b038a418c83e872b0e72461430e87d5191d0cd613685a918150606043904b030202f439596d91935021e19a836917c6021c012833506d244242d4826d131e262c1b38477a9162ed49de43f5a0c6464a043c33506d2021c5f143818d3e418c9c196c0810f0cd41c086e307ea392401282a106d201742d48ad71316316c0b481c70e5611dc5ee855f09b2442403e836712be4ef4845907d05c60b84831953d010e0f5c4d48053081911de1c086e3004a0a8419a836900ba0cf451d807713362f7a1fac33506d20dec10e83810dc60094150817715ae298c0b482d11dfd0e061fa833517c60da61b486cb08ee0e0459a447788ee01741b485a9041a15842e98489004a47b43de847907020ce42f2838106d2083441f96848bcb15243d483030bc91ea616881030ca242ec1a3969b021e319a3c4d09b18c517961b996f30f1111de1b4838123da1ef45814381a2960da6b9b8cc5166a0e041b48cc506e6066419c87a908ee1794631447785a20ce4012825f02d205dc633849d16650e0623b83808f535cdc3d441038ca2040a3d4c47700ba1cfc1b483050672331453d8e25160511de23b83390f7a009412f87a9238e24ec586447786721ef48c1802504be11dc3d687a98f52071a3d6d1c70f7a009412f805d0a9224ec5218b0f11d602f42518743098a2c449af87a98e56444a3a1d035266e3aea23bc0250fa50cd619a8477042e372c5f586cb804a26ca23bc4770d961d0c012847915ae5b4c0e3474397d61b2e19c8335042244ac19a973318e111de19c83350f7a1374620852d0d960cd48c1893b17e90cd619c8743066a16a423b83390f521da43da8df314c91ea619c87a900ba1ed42d4837b24624bec1a38ad907de2fcc4328bee8f531da43da837b23e60e4a3c4d69b1b5a5b3a3a1c3352311071e2d081c700b90cd62d4876f066a1ed41b787471c6a1eb43a186df012e44242b6d4e72d16418a19ac33522962faa19ac76f0b5200942dc837b10fe1ed41b7874720ea38d43d6821d0a5a14cc3a18ea70f12076c2b68c232da231042ca82bd2dca0cd48338077088e4304733475dae9e017226bc05d0a9205a4b1a42898b9e10320e3c169060a43342919196804b01741bd8025038e135c14497391669135e3ae81c7004a1564278828903960d3426b86e30f3e0b4419c89c3137e319c1878191038a1ea463284a9017a432c07287df2376421cb2a957f0fef1b643c947dfa17e01b4767945702be1fda3d4c025038e1d7426b82d106720a2402e81910ab21e7c63384f1038a26fc4e186e30b4a12e421183b118c6194425791090d62117cb21900889af1d74144834d0396071c3d483390b4a31b463287bd09ae57c4631935b18cd1ea60e38559136e2c0a144c1c7004a169419c8bd9138626fc0c6820d2ab20a223aec339038e4aec638447797b211dc6384289831a0a2223bc7b508ed0a261b98c9c838f00942ac85a509e216e402e876f198a0a243bb81911456071c39f87df0eba563c8ee91bb2466248c4938a63155a072c54087a9126e2a0a3d4c34d24fa1ea448a8521104607b23aec7df038e00940c8805d05121b8c66285590b4a13c41bd87f92e720d3453f8923124e19443ae8a83038a1fec540903906ce26c23fdc559032213c40e287770ede16942dc8df50972468c211906705c2117c23194f717525b6499d475d80ba0a2401287df06f6169466281c70ff25ce453f86510ab21254b0786bb21f2239437f83830eb91fe62ac8a6317ba52248468217126a2f7a3efc025145606443bb83130ab2169427885b91282563c8dd923306ce1f7c25f899528421fe23efc02505121f7c0e3879f039625045158947012e32444eb930b0ff6057c40b91a8928f1dbc4a38aad15665be44eb4941838e0a243ef834d03960b444a08367134e320c05e84a92212432c13695d4934f0d9c0e387df069a00940c8805d05121b8c2ac85a509e2194425789a7038a26c60f8902f2056173c7b949a786ce250414481c70fbe0d3416881130dc6138c7fc49418512071c3ef879f004a1dbc2788df5128e250464289cf22e1251e2ac839d012e38bc624878116f5250602e85a5004a0a243bb81c70fbe0d9c168834d0ca2) (ReplayFast.packedGroup 6 0x55340f6875f0d6a0394290817d18da1f1419e960f1832319c1628271279a319425283c708f211dc1c189d12c26404411184c318c511de4aa864b204d0f1e0c8855d212e430c2b4417d83460da40e58dd7116a43241be80872a3631c41a681ed0a420174aa680e52e621ad471b875f061e270c4df8191117221f445b865b063200941bd82c5078e15b4354827104de1d345dd817d18ca584c631878908ee088a0bec56d00ba375c45a834d2a9a0394b9886b5251205f4633967916691d3636185ad13ee05bc0b8879100521cd476b83df0c090f1e0d1837d06d2021ca8d8c711bae22d40e58e370ec20174b98834d061e26f44e088b91112153c18c802506f64e1c4aa872b0c960cf42b68987078e1aa41118f6a86d30df41b4456d86720cf460c437d8632021c012837b0ada0d9c187948b2de61d2c61f837d0446023c35f90bf226e025a1becf7906fa3db238dd53d20c63dd415b8273275d1b5e12182b68adb0c64043802506f647441b3830f29160bdcaad96f30e8a15b47a9822311a2023c33846c3861e1574939919a8d7f0c3c1b38f348adb09b4218904f21ea1cdc86045198e5610c6942908a86d30c645f141a3804a45dc0438369060610c428c802513be1e541bd81a30f8a522c46883670e8a1d2c2d6856d0d7d068e0d188d10d7f023c2ae86719b5209620d1c02511a227744ef81a28a330da4012830306320dec111965686d3021c2188369069a1e54012837b067a45dc4ef89dd184a146418788d106ce068c3e290228ad307143024519804a021c218836922ee0d3418c837b044658ca0d1c08f0ede16b413695d9209e1aa44fb873504824f3c83b84d72476068a26bc133058911de1879319261510c604380252a3632ca1c9c4ff08f10da60128be50633021c1c9843106320da402e859d25024b8c53d446da6b24a1218cc3691bae23043fe805d0b3a4a040c68373061e0bdc17f87a10a5a0564836930b2c3603940878c6300da319c256831906fe04b221ac06d213a3212218c33d05410da61b9830f05ee0634797836905c61dbc04b89e9009e321a150c025054245da1fac72b16490e4e19e80872a364624a8d96d118550da61b9830f2de6522c2968f2f012e076c0c693db0386022441742a1804a1afa0e3c0df0b564cea0c0d36b056d05160d99550815b13543538718810f02b402e837b004a021c110864f15ad021e19e8145015a4254043802500ba2bc4573859d2501051619e80ad010e00941bd8af706ee1da496e81451a3e03f436b81d904f60b020a2d095015b0cf40e3818100ba00942ce9281015a1b8c1bd87950f8a0514113808715aa58c457341c7867a06042ce81c7010e2bdc56a8a3f0ed255ec3a486df22062bb20e3c33d038e021c90541c7804a021c19e837b044e15a457b40ad810e017405681810b3a071c94091e0838f02b40c08145067a375c45a808712522b520a2c05d010e06042ce928123c200941bd929c815b021c05681c7010e4ae40a240ad854202b41b48b0b2c42474435a86df165a58ec57043699496474452442a1804a2cf495c8b38828b2bdc19d8b18815b021c0568145227247040e3caf306762c5a0a2c02506f6089c68c95190a8203940878f25010e2cba056c025167a470459c4087804a01741bd81450f2a021c37187c5015a167494082a10442071c28c897515b1071e012837b0542088402e80ad028a167494080870f2a1b8c3e281c7004a0dec1508221028a1e5404386e30f8a0d9c7bc834d15ad0a8602e8145015a167494082a1212a2be219ac6bb237d0a8602e8145010e02b42ce9281004a1e541bd86e30f8a089c87d81c794860b447b040ad804a01741bd81c7015a088428c8ade838f00940a2879506f6021c37187c5044e0ce458a80ad2c622b7a056c02506725b4458a4087815a021c02e81450b3a4a0457c4087810e02b60c08dd71172222402e854f04da5b440a2873f06ce502c056834d15c2316c3548a070eb102b60a2805d0302375c45a911504da02b43ce4181804a2c120a2c14511f105b64c9809706ee1d240cc9599040a2c4c15e824105590516585836b2d1658843ba87472cb209b436f82e52816025cb25906320fa1cdc8c940878f72009602e837b004a021c2db81cb03025ce412f84ed0a9216840a2816d060a060c19c84d70eba071c8259181197e2014405837f0e561cb488483a3219223a4b3f91ef2516326c21b8431086a218437e87010ce21d9c326874d11be22a423686c282db0cd40a2805d010e0a841a6873f03020decb9c910904da266c1b38aff02da0b02150d10900ba0514012837b010e16a40c0973904be0a841b487b50ed259fcb6293cd0e560ce45869185161d0da6150805d06f6021c0c0973922710cd602e837b010e0604b9c88f8854301741bd808703025ce41504145a212009402e837b010e0604b9c825f066a0d343ae81450a92599439f87bd09ba1aa438d871f0d6a192cb9888f5234a1d5219ac145004a01741bd808703025ce412f83350eba5d448c4433583ce0dec5858393160d0516884802500ba0dec04381812e72097c0a2834d0eba24bc58342a1a4ae2c2a0c0c2a1166a0a840438181069a0094542875d1482249c49185a9066a522c884826d2b520fd219ac02506d24422150c4770302021c19a86e3004a0a8488482d106720d343ae81cb0f3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a765648ac722c62b2a547c10f14b12a1678d900509fe406a537c59b017e313a05bc1e7016d2996257806f111221f44048a648c0f181c0d0916d0b8529966878d0494ab31f497e8c7e914b22942b98bd292132424b0e871e90f7151c43d4a4b81d656e43fa80bf2ab90f861f08dec920b00940b48afa8ea306c448246a583aa2de22d9c25f177115be1e584970b66155c0c180eb23161a9495587510add292620c86bb111d291e0c8962c948b134c2334a4397fa00945a54a3f951e00945294a3b97ee00945a24a358aa646aa503c5612619278e0e58bec93bb2f145c2834f16a1276e6e08d330246352a4ecc765020517a62f493f493af4f5478349d1946a4bb24e7c0e5136126ce5838be725da31b24d8c49d2d7d21ee2cf887a934f37ec7ab83ed1eb5266e08f81251bb9263e0918e3e9317097c5c54975894a2a524aac1830aa24a1a4a3c7a9156925060198f44927705dc0ae49378922129c670493599e600945e1492fa4be340c686848b1a2507866cf81e08e9b33d43a6409d8082036404e85251c21064e0c994508e470e7c1d08722813b006404e4919864a0b2247cc5af256e18d234ac6af18651406012846d0a011a46007801901b1177634885dd0d291ffe05282a50ffd23ae3b493cc91c329740128a9a91bf09f406c48bf8b022f323fbc05b0fed224e2bf92e090ff160499948778b1e1b02433c18d040d219667780251779080e113820290bf12bc67b40c78136031a196c2350659213629696f6905f005c72480da901735445d84801a4e2081a064c04b00a61192062c0c5000603223fdc11100ce44123fcd6e114211fde016807280cf019c08847ed87c6138a1e1c3e307851f7e11990a30d09100e20190e28f731c1c97f47678ece1eb62538cf88f53246455547898dca52b2063c039018e0ea23b3c767094a2a8a3b3caab09562a723b0c62525d51d76049912f0cce4faa3acccdb19d20e9466847578952128452a474d986e33f42508d068d93128455446c7ab02040436a88bf0afa14ac8f4466d968e2d141d28b4a8c9b2f0c35d8bb08adb52fc5fc451f8b6a21dc449890f0a3e11ba2b5c27d20fa1e443428f988ad305cc0ab959a8aab010495380d887ef09f43d585590b4a240ca248aef09ba04fc1fb4519821e31da25ec35f27710fde13e83f6896b157492097532e8103ee25e842301f6468a23bc4af18e511b663a83a518e5102601280bb01822a521fbce69223659ec86e43c789e21b221bec0b3074623821bad0f90ca258021b4c6b52dd90d4e2478a6e867b428c3ab4339a15a41946f642a182aa50320d3c74505ca48820b6c4c10d8e55fa081c6510aa612bc39f89d921f20f2c081887d02360fda043c73f0d76021c1e5856a810f1cfc2da865121f20f2c9a1405f86c60c2c3d0405d817a29f2012c37b00ba0094043819d0aae017c0d381e70306088419c833d0c9e05b4b8e928718563064534962101d61b7c61041ed8e960bfa0d3c1a700be15b20d3c05f034e0cf45e341a7810e067401292b282db017c012924480bf0094043819d06f605b4110805d03da1da43a4957b0dbe069c2ce805f0672193c400825f0516319c8818a7a85171da4abd86df012e1b6c1ba908b0eee5a2c83182dd22bd017e0f6816d1316017c531828b17c5017e0b681a703da4ae45f3876900ba55ec36f8be10932375c45d88e90d6a1e540128087033a0dec110830505a2219c19c86ff1e860d4c326805f10bd069e0f687692af61b7c35a92b9004a021c0ce837b02da088402e8557060a2f946578c9f0c9e060c54382d1093a03acb6d87f5100a04ac0f181a685171da4abd86df012e1b6c1ba826d2cb2593417282e321ad07b60128087033a0dec0b6822100ba155c18281ed1bae22e444482a10c9e0a2a150c1ed1bae22e4404805d010e155c182819d05425c740c1880123b24a1c500918913e627bc546855504be0d1c072815f2116323c2d6964f1cba0b82150c1ed1bae22e4444805d02da021c2ab8305004a0dec145cbeb17c64e1c1b3851883db0094043819d06f605b4110805d03da1f146578f6105a22f943278a8683db0094043819d02da017418289dd17ca32cc0e595f9067246046448c6b04be46ec13683670eee43d20b6c087033a00941bd81991a3e46e41b985810392075c0f683690e9205b4113811305420df419c8dd7116e204c45c859d010e0174182819d060243641e3825f02ee05a4927971105160dfc328866d1e210f1e0ce9101096a50321bec2a1004a0dec043819d06d205b41138d1f03ea1d242048097114e1ad40cc83732b3207b46eb88bb11d201740eb91b9242a0ce46318c6700fa1264a9e88e3284a1a2c8ce42a1804a0dec043819d054246e4581436983da375c45c888906f60094043819d2372347c02e8557060a11b48c44319a7da01ac8bd42dd8e6e2ca20b6c19906e61d24acc802506f6229c043819d1a3e075c0e491b900ba0c140b68c6901660104026804b00920c0412e90d90c96042c12f924f102a5c42150c37b004a021c0ce8d1f0d5201742ab830503da375c45c888905424e1c395915e85430dec0128087033a46e48e0918883db09f415041a38326075c8b0417d909a0b72043c33906d2072c1be81a31bae22e443e88b70cb622d4864805d0632021c012837b137e270c187951b050a31c41a68e372e62) (ReplayFast.packedGroup 6 0x1dbc0898795076e16fc2e080252da2306c0e380bb0f8a3aea32cc975076e044c01285790b3a172446087fd02da0154b689703183603943e18c7c8a332d64495416d82da0edc280c02518c113361ee8ed6879b009466f81c124ce333a0b6c3b7004a271c26683cd076e19642df80550a320eac4ba91bb0b5a22c445b8881102613c42b181d1031a167401292330a0202f48d4899702be05b42858c8d18ed14060128c74899b19641e6851903a20edc01284cd238222c445b8c7918ea32043b28fdb210a31da266c659079a14641db802523821a9c45888b5190244543b2873f0f2e11ae35a91ce879b0edc01289c70a324704012859d076e146432c899711620cec60d88b9111222d488a8055079a15742a7831319021d9439f8bc90f2e0d1c35a84cd0b5a1aa4419850d0a161cac9c387550606192ca4787190886198a1e6c51923820edc32c80250b3a14644cb846b12ae1ebc25688b1116e204c19d8c1b117221f432d8881116a44542a781d1062601542d88c791392271464084ed01721d9439f92a110c21e5c1a384170d6a198c63a846d0a0202f4514872d079a57ba331c18d0b7e0c3c0f6869305920a140fa92d30486198c4dd4579aa5a2a4a28cc3b7004a31f428c8313076e0154012857908f2220c98545798a3219642a781d1076e01542ce802512ea0cec59b84b1183622dc409930b02be20640f287d90af249e24bac46b076e255e0128a7c8a8f0f342a345198b3a19642a78025076e11aca6485c500aa0c3c45a911506260634a8d8373190256f44a7851920d9220e4e589c709991ebe0128c728da712c44ba4659876e18060128c7e8af31cac1d180b324b631d224fd311056d09fe014827f264511ae971805487eb0d8c4eb43b786c60154105895686cb1b948064359ad063c2202ac36523820d6401285c100aa089c87d8c6103320d941bb8205245a1da496e8afb21de22e44e389cb14fa31f463f83f514ca31cc16e83b687eb009453e8c7d09622bec2e0822702ee31e41fa890527923c0a1b2c359004a0d9464044019c063d840908e6486cb0d640128afb21de22dc32d88b5222a22444e389cb00aa29f42e082270b3a066487d8c6103a20cec3b28c1b06ca31f463f8bc90e7e0d1c3cb8579040208142c880e519b2275c63b846b2bfa31d435580d708ca0e8c1dd8ed118f10d9653e8cd92902273c63b435986ca0d7c8408358877b176c8798e7886b30d6487788c10ffa06641af8055004a100424f81db0ede43ec8d6968b065e0cc407282e305ca5214845877902122b9c04b830b03da364c30287af217e01b49588129077a463a24fc40106b243bc45b865b102606641af85510b7e0c2c0f682f700be0a1400f802703ae41b49ea82e702b20394087841b00ca05a476c8ed10e560e8c24f8c7103a20cecb888819185602cc92d8c9a893f43bc45b865b1da20e8c76c872b02d2204c45a8551004a127c0e8833b2e22206400280b324b6325c19a8c90893f31b419a8c6688370bfc29696f30b5a20cc8528605058609c4555440186b243bc45a911500aa2a245468a8b08022a34544835f14f6017c4a7906d021e2a0a200d1ad290a039419a8a8286b30d941ac43cf89e219621accb0b079e46b4072835903b60154520908b290a2b94580914121022c1a1e7c36516162be42ce835f1612153ca2288b511724454444833b15ca1004583939b0d521efc1e744018e7e1d943cb86b5129e4eb458043cf8f160c0c9ac43198d6a4eb202ad0951c4e00941e78055132631da02ac3cf0ed24b74713802518c21b4c1e7876925ba1ad43a483770332389c0128afb21de22d444889c7139616fc63e8499083631d419d86011106428460d80e518e60f248368205040e0cfc03d858d03b239740bb854300520c64a9e84010482015220dce27079e1da496e86b506ee06640128afb21de22ec47488b910fa22d44488551138e272c2d783f5258e31f424c8a5518e61be41e595090d1611d41f9841701ca0e8c22f8205027e11921fac25f1db20fd487243cf9c4e0f3c0128c80879f389c1e78373212a03f487788b5222a0094630876518fe492495a43cf9c4e009457d4181a1c606021e6c59d265a0e9424f8a1b079a0f3c0b2843b0e5a1cbc20d439b9d7e3aa43a98ec8816b43bc45b865b102622d42ce85b109da05a476c8ed101725c440cf886123521cbc05a839b27451d462ae87509497124452541e181460782417c023105d151e2a391da875737dc1d540098012442a497d5a305b11d363a6892e90bf044c42f47898c121e22576c19b00d50ef639b83bc94870194521476188b61d824cbc603132d26962489174876312dc1d845df8bbe314a275c39d09d517beb7989a4804300842f7407b80f6492a3f1c01f0fc50eae6fa83aa801337dc004474186e62d72349c30f1b6918062cd87408bff17fc3004437886e1a4a0cfd0ef1172202443e8889116e196c45a85510b6212ac3289179033e0f92573c10f012e4c9a3bcc77926ed2b8688d959d1cd12b7e164924305812b662ce80bb0962313a1dec3bd02152b5624c85450ca20f2c1f984ff0b852ace35a88a687cb13b40b48ed111520f940d2487f8d56035426a887e941f25ec0128a0e907b2d4c0128c0288b3116441e4aada0ee1c62428c49b19ad1fa642887e895574354342930705fd2a8e5ff80251699)) (q (ReplayFast.packedGroup 6 0x432465c89eb161229e40c8830d19460a5c64c82df18520d4613693bd281617bc8c942df8b3a171c45d88e9116e220408985c1059e30d456c4297807201942a2859d0b8e110c1b080ef16120c340f483570b5e0a5c67d8c28852f0644258859d0b8e23043fe80bb059e23cc097815f00da556c0e141e9997247f463741cf8eaa473487341c78ac60f3a0d2c6510a8d067e3ad8755060e1cbc39688c6831305a44b591fd15f1061e24d818681174274575808b02cd003625688b51122432489a8c4b01d64dcc20f87a703122a7c006872f0e5a1af20c3d0c92c72312c9b9841f06a206240c387ce82d7057cb80415382d2207440f8813101243da077c8b9101222dc40988b52192072c0b4818325165bacb88403980ca054c01c8297151603bc0b58237151105ae0c8830d06aa416c45b8881124e248c3b7854503da067c46488f30e56257c079816b1501067e1aa8191061a07b41ad8a8d0b3a057c0cf918d261629fa0cfc92712461dbc39584ff12be03cc54084a502d610f4345868d22be26bc534416b924e248c05980c114d2418c9e740f38b5e4b0a077c0391516054c1ad8a8d0e7e24844928065052e0c4c02a85c1148205a40e38dab05bd03b614c90988073178c0a991d502a60d54b45835b00ca03cc82d88b9101222dc32d88b5219215142d8817701da2324395895f0072060c94581a501ca01b40778cb7196a279c39f81e92ac60b048838c8a81df03cc032905b117220242a28183034a01b445a90c9251603949ee830301e601942a288f30166416c45b881302a60d5445d88e9004a55c42168147000a122442b82a324921bf201cc0ed1192151447980b30b3a416c45b865b0a060d541ad88bb11d2204c5858b09127e2514583872d061600e457293cf085a49b42f74039807218542ce8857039e030415186b90d6e24341cb40ed86b6416c45c88890a8a16740b491b712d62c2439f80ed231a1d540778afc81db05a48db8b0906b625ac185905b116a24fc4a1816502d61cac076895f160204044a283552d160bdc16482c105c61b7413b8d9327da42fa065c0d10196190ca9e40f38bc6054c8ea806502a605dc3b7835b062601545f58be917ce2b5c185819f0d6a1aec0798be0833f1674a2288b70cb63b4445d88e9102622d488a8ed90e5e1cb4395873f033e05a402a8989131a009495a85750ec65c440e78bc7068210dc592885917be231425293a4839f0a6415181cf1e2d0e5608684cc85bf05dc10f8f0882a7178c1b0815282db08541ca415380ca054c0b68c6d18e231bc39f89bd138229ec1ae81c716c22be20e3c19f20b622e440488b70cb6204c45a90c9039615140b48ed903064a2cb8881c71da107a60c183e4838f1cb40d2971b0132071cb5640ef8c96024cab140ed8e5e1cb439f91150a8a13b42d886bb11fe4b4407694f103d203bc3b1800d11520f4446541c780721f9440787c705be10820b6c15300aa2f620a9c06502a605b48fe8dff151905b60a980551bfe298a0a9c1d10a8a16742d8816d20b647f445a88b7117225ac58589ed13e2432432d8809197223cc50088c90a0647640c1928b062a1d3c01c81a507ca054cb8d80990f965ab20b6c1d109da01542ce85b102da071c14b8765088611ac82d88b5222a21844a784172a2e2f82235c73f00aa2b5c0cf8bdc888701545f443cf8b5e0ec21e6c60511f607b214bc05514c5071e02a8bea82db2f9c02ac0552a360edc012816d190107061e783dd23f105b60b681c703820a5c02a81db079a16fc3b78f93210a0db44d643cd8ede35ac1d54297838205b40ed87950b7e0a5c3b78f93082e0f342d683b70b3a170447684a7017a22dc44086c5087d0f3602a81c7038216b4ac7816d26ea1dbc14b8113031a0edc2e080251e5e27a40b78e11280a33743698662852f070402a81c702da0edc01285ad2b1e4dd451585191e55070602a816d1e5e25d402a81c70ac605b41db859d004a0a5c66f81c10936106447680bd2da25c0c45a88b71182306c072889111021ff4af6812919d601b4221429792ea416c45b8881116a22440b6829700aa071c2b183b70b3a00941e696d12e06306c07280bb18ea129c3d3806d18ee110e33389a4879b25d482d88b5052e044c0b68795076e01542e0802509ca1f14b6897031836037c07280bb23d6335c4d88cdc852f05b402a8f2f085e07044ba905b116a44540b688c10ffa22440e38055076e009414b96d12e06306c07287c3079a1a9c63b846b25810f360128c7c852f0edc24d87ae838f05b402a8f2f12ea044c0b681db076e01542df859d004a025c2bc85c9116a22dc44888810ede19641e6855d0b5a3e4c20b96d12e060db460d8da9038e0394b7280bb10e2142c1d19057052e1f64b868cca852f1a9c22182968fb30edc3d7c02518ed0f364ba83b7022600942bc859d0b9223043fe88b5112205b402a96d12e06306c07280bb079a04ac3ec88830f5e41c463a47af876e1eba441c0bb004a333466b83a5053628a23ecc975004a0edc0b681130af25b4460d859d0b9223043fe80bb00aa5c0c072812b116a2244084836d0cb21dbc04b86a70fb21ebca4384172a0a0a6c14984f71aa6059c0258d968fb325d401283b702da044c2bc96d1183616742e480bb00aa5c0c07288b511220f343d38659199a339439f8f67153d198e02a855d02da) (q (ReplayFast.packedGroup 6 0x556c8c982b12afa0b0435a92390311061e18596d7043e06449cd835d277a00e42c081dd06c2067c0d294c10ede4dc439f82750aba061c1e393cf067b17bc3c0839d2e81061e01c81dd04da0c2c1ae96f327365b5c10f86b12db237d49e7872b016655f416086b501ca0cf44bf9239030d0cf62a784b12a8222e446088890ffa1d54aba812884eb00e42c0830b03220d749de826d2326259c2f741a584da5bcc52f8a5d123617bcaad919305620b04072923902f62964b6696a2833f09b4b798a6116a626142f7955b23260ac4abe82c10d6a48e4b1d8bb280132ec40048ba681730034515855d0b5a0c2c1aa819117961dbc00c968b271e10840cf84890f021cdc20f80b9166217c413a833d055e0accb7381a50a0e53da210c00d145615742d6830b06aa06445e5876f00325a2c9c7819f0f021cdc20f80b9166217c413a833d056602cca7b815f0392237220fd42b27e60ada0cfca2b0b5a06445e5876f0032067c83e91bb2b1e1a7c59843f996762b8c1db8ad087cb2cf41db8ad287c3297c02a8ab687a32ce41db8ace839b00e40e687c128210f365c28bc30a2a2f121cbc7ad10be340c2518d0c8723589c1f0811b024239121a8c0832b210c7e03f930e825f1b5c09742df9672082c607429796ca55cc5a04187830e2ef2139ccb32b562f920f4c4991539073e429831e838f129c2588ba4834b16442c084610556117a0cfc76f164a16b4ba0850d20fa1d84028c0510301062652f8b512c762ec200cc0230032004400f80b8830f2ebc5a7963b14b905ee24c84b114b105ae3ba90fb071637ca0b2d40f221e5032097d68b05660adc139827504820f3206fc2c1026e558a05cd68b2b0d02d62a8818322ae4fa2045c4ab0ca244042a7860680731dbc4d7400d801a00e43df811300aa170411b835d043e0e42006c361007201942a2859d0b8e22d40f480b501de037c65b8b0713ce1e641ae830d032231b43b7800d06a2309a006c5450b3a171c45a879918da03bc583819113ce02ec479815f27b600340458c8a801b15142ce85c7116e22d43cc8c6d01de2c1c05d88f302be4f6c0b2873f13ce27944f08813039602e40068ca12ab60e54b0d808902cd037e0b583570ede0c4c097803900ca15142ce85c7116e204c05a81cb017203bc0f488b910fa220445a8361004a037c58589f313da27c40c38c9b061a064465280bd10320b7c0d2815f1856323c9ed8d0b2139037e0b583570ede04bc01c80650a8a16742e388b71102044c02a80df04da26bc9de940b03ba464c3458189061a06442f7801713aa05ec98580bd1b66274a0c4c5c1043e5b5a06fc03900ca15142ce85c7116a432444880b514f205ac1ab876f025e03bc0c4830d0322067c0e388f302be4f6c04580de838f02ec622419f812e268c16f89d481bf00e4089812f01be12c403285450b3a171c45b8813016a072c05c81e9117221f444085c109d2067c4ce89a1183e307405e81a4833f02ec1678e9883132c0457f82df15c905ae097803900ca15142ce85c7116e204c05a81cb017203bc0f488b910fa22041b0816b23fa2c2c4f689f1193602f440c81a502be0f420b5c03900ca15142ce85c7116e204c05c88b910fa22044e089bd15f2319405e8819034a057c9858c62825f06240b58357007201942a2859d0b8e02d40e580ef03d20d840978b0b18560c3405d83e511e505ae1ab9198825f00e403285450b3a171c45a90c9112202d453c81e90e7e062412683570ede16bc25888bb11d223043fe88b9111201540cf830d032205ac0e38c21025e02ec5c041c7896e26540e3416b83120d5c2ce805500ca151401c81e90b8e1dbc39f819f061a06440f6824d0b5e12c445d88e911821ff445c888902d6268c60e918d0e56257c079412f984202ec16781cf025e194421a419f82261704628418980ca167401c81e906c202d40cf83970312072c1ae8297061a0f921cbc6b10a8a16742e388b70cb60e5c46443e5832207b44f789f3096215142e388b910fa222445a90c907ca32940e392cd191e0bfc85f873b00da4d4c3aa43e582be4dcc2918ad507a34c2c647429786ba067c35880650a8a00e42ce85c7016a03bc45b865b03d222e443e88b5112243248fe873f14f226fc4e18af918ce0c340c881ed038e318c14b85c3072f23cc281872b01660e8c4498b24838f06440e342978962151463185c30ca213fc94c83f8833f10bc01c84b100ca15142ce85c7016a03bc0f488bb11d223043fe836100aa17047a780bb06760b3c56c88f315f204bc07280eb02be0c340368c6724a24c6c211912718c502d603285450b3a00e42e388b703d222e443e888110260d8402a8be717d626344c480b50ede067c5ef80bd052e2f1c4d781c901725c440f281a515ae057c9858bdc852f01545ef8be70b3a0b7c5248be0833f02d41ab85af19f602d43b781e900ca15142ce80390b8e01541b08beb0e7e2f9c25888bb11d223043fe88b911122f1c0b5c0bb059e073caba812e816b07a403285450b3a00e42e3805506c22fac39f8be7096223043fe88b9111222d488a84ed0b6200945ec81d10eca253c43092b517c2105c33986b5016a2b5c0c8830d033e0f54849848717be039405e881902d604a20cfcbe7256a1ae439f8989131a42c40cf41e9996a019401c8361088607a41ab85450b3a171c07788b51122) (ReplayFast.packedGroup 6 0xd543b780d10b820e34a08821f065e06640d382e303da08dc8d6968b290a1de45738097048a181211bc5c106160d541c6821f235a03940cc81ed034e5a2c00c8b5516e629444b38ac1059e5acc6988b6b0166419c734421b86aa03443b7830b228e086c00c8db700ca416c45a889121922ddc5b98a5112ce2d0453c8b6d05ee556c1ca82e302ce02248f8421b91aa034400c8b5506aa0c2c0c881ed0032096461d82d7012a575c73441f1851a3f4a068c0550b8207c410f914901a107c611b80d082db39641498e5481a305b41aa830b00aa03420b6c00d061a06442d680191b6e0d540f6816b8aba0c3412c82d7012a07c201cc55d007105960b58ca6825f188486240d18b822caa065c5510a9a2b1a01cc1712c4500662f180d1019632c41738019061612f41b080d1019609cc6358019061653fc1aa968b01a2032c4ef803904da4ef421681dd01be0b9407c957d0c7e1c6a068c21b0031032e06880cb025e01540b2942318de47f45f4416580aa0064185816d071e0d1c58491d917d104be5ba80d181a2003400c830b097a0d8406582e70b3a22c445a90c902ca26cc0978bc915f2553c5ec412f916222d488a8347025e2f643b2894f256a0da45f0412f868e22c445a90c90b5a47f457c812f251505962d68c7116162fac0e8921725160d1c097c0e505ee0b0486d940f04e21cdc19640d185ce006418584bd019603445608b412b062d92068c36116ed032e065800d00320c2ca7f83552d164e3c2d6803903ba10b409982b113524f3c3c0942e81970d54b458019061653fc9c7812f01a2259c065412f80ca416c45a90c9278203445a08ac1030600e4930842c81971ddc3b781650f0204bc065813302762bb429e90f082cb1ddc3b785ad20fa418c0b2852f03d90b9e6ff801885bf16acba042b182024a4a068d1d50031032eb7980d1019604ba068c56901a247ea14bc3970ece2a843648ab484eb1f4c2ac89b684cb16b4ae141cd950e003452841878b161614320920c80330c2c93f8187196200641af830b2dae082c0e681e7030e0fe48d38361076e2f141f083b71786414c45a9115170a1d940cc835f00be0bfc836873b021e19343cb4187861600641af91a7030e32bcb6b8019041607340c38a8703320c2c1af82ff0e8a14cc17b81ed2de6469c2df836100be56bc00f802703ae41b4087841b00ca13b45828c6b16e232cc2d081d10eca327c4bb849d0d760d4c28f8c89192a105c83592d2839f4834a0941878032061c185835f234e0edc5b941878032061cb6b820b06160d7c8d381cd0312067c0d2c4b120a622d41af83b700be41b4072810f2d7e2db20cfc361076e2dda0c4c54f076e0d7c1b083e507a22b0caa08765116a44544a792b506322b2a0c3c019076e294203fc90f04ca073a00cd6d7043e006403f818719625b5c10f801900fe061c0c8830b06ba4e6c0c482f705fe14b43a28191150e56bc98581c300da32bc39f8c6b17ca1e648d78c8910f212bc32896a883130d84659418786160d749b880b9001901fe00c96d7043e2dc4185939b06c201fc5c28b51178a297c28a8bc280ff0d74185937100fe019405cc55d0b5a06440f696f305ee56f417f802702b20b9c0ad85390a1a20cc285930b0ef618147c98425002649ba03fc36116ee416c45a9115052d01a65268a53223e298200cd6d7043e0644185835d2de64e6c1b0876f007209b49de80190b0207240ee8187017201a46088d27156e28dc69185ef2ab6522c9e79193056255f4160873b0166594406786b501ca48e4a7b8d1502be12747fe9689260a204444b81e51226159c3cb4069adae087c0c380b9007207740e48581061606441ae876f00324a3c13696f326e24e6c0ce83610312157413a93cf20fa0ac405996510e56522cabe82c10e761ad407281a505f21084067923900d201fca7b8c0505be558c0af849d13620cf4325819e88430e7404b847b08bd01a607280b30aba0c2c1ae96f3019e01fca7b956302be192c19e87550a2e07ac40e88251026245c034433d91ea23dc88a881300d301a495a42f981660c2c1ae96f31472304c69280cf247201fca7b8d172ac6057c24e96890c9623d440887552cb607920d2c0e5016615740c8830b06ba07b4b79939b06c22ae44998ab5019e48e403f94f7155e558c85f815f0c965bc424496bf11ea067e408875503ca144c723418980721604185835d277a09b48c989df0bdd02e601c81dd0b020c2c1ae876f0032530413696f326e24e6c006859d0aba06240cf80b904ea4f3c0d296511332305406784b12afa0b041ca86b501ca3b8c603427583220cf20d2c55d0b0209b49e782b101660b0407296bb02be142ca7b8e32817300342ae80390b020c2c0c8835d0ede0064136893914ce02e42f785170a9a4f3c55282c10166594470880e51ac9067e185826d06ba530401c858103124e6c1b08abb147a34a460b80b90962145caea8ef2831300342ae81912dae153c45880b911720e74aa188892e82142c39d872b261205120c3c03903ba07242c0830b2dae087c0c8835d0ede00649de826d2de64e6c1b08187169a296c5e08bbf12f62ef439f85ef2ab64f3c83e9193056255f41609651019e1cac35a923900fe2eb4ab1849d1ffa5a249b9864b11ea0be20c3c03903ba160418596d7043e06441ae93bd04da5bcc0c389830bde)))) (q (q (ReplayFast.packedGroup 6 0x336c0128ba281bf00945cf40c5997a00945c240b98b5a5732050c9c7004a258a01cc2f305de0caa01ac33105da4462003c0cd084e1b02001d6af203e411c37b9042800306442ae84f1000236dc18780030c82096a001c74b032213c42ae82fd05fe07142dc85bd0006096c12c865f0cc2023c53884e71baa0d743e240039a8a36646c78321109d00063a585f3032216b4000800320fa1434ad795288007000c00c80010b5a16143c794b90cbe1d2c0018019000216b42c2878f297214dc3674003800200642ae84f1032207143a592330c82150c32383df00061c5c38c877b0f7a0c3c17f82fd04c2023c270800705660c8446d83730d85001e2fb85f5019e111c0ad8f92800713c42ae81910c82000c187825a800713c42ae81910e96150c3238641038a0c3c0f68261011e000c15282c501420dcc3fd40038aba06442788641061e0984047874b05fa07b42a186472466000400c827d038a18bc01c85ad05660c8446d82b906e6291cb46842f0d86000c2e78007006a0146028900920261b9c80a405180a21bc4375901880a30d94805403591c200d40288fc52016200c46b85dc80a302e40288e9f02323ba205cce9d02323b9a028c63b1e7e19ac4698497110900d68049013202a3b942348fc6800f006402880b111c2001c1c18034816340ec37786f52089014602886f301231bb437b904080a3238401a838314a900d601a8117023e3a9201aceef024a3902001c27d0005001e00c827d05aa300467180eb1db5000e001901f1d46405c78f901d0dca037a001c00310063f3c73f8f131dba412408b8035013243f2001c835106e0a0c45788430006001c4d58117004a0312003cec51d7e18ec76340039df23bdc31d8efa800315742788191038a1d2c31780390b5a1aa4358800128ea0aac187805105fa1e0400192330c825a341308145011e138c3194003803209f42df85b91aae36e46d0809b04ce0c4c46d86c280031ac43548019007206442ae85ad09e2000415480032e8204b4afb400380021ac43a585f70bea00e40c8855d033a16b427887810efe000c82892330a865a341ef816f2a7a4132001c2a904fa18bc6ce8db90122376c33a8da1100621cc41a88391aba20a487487eb296608f41358d391ba6000c00395f707c601d2048cd9d0c5e528c6ec8da10c1e200c41a8829047500063a585f3055a000415d826d061e40a2000c5ad00721ac415680510efe02c42dc87810d52006413e855d09e206440e2819d09f202e427284df022602441f18d9d1aae374469c80011daa1f9c6e9882924aa0a546ec40518d621aa400c81910aba16b4278850d2e820144096d2330b0a52e43c640b98aba13c40c881c5007216b43c0877f188202c429b8dd11bb637546ab86ef0e9a049405c8d6701bf078c5b940b98aba141c90e88e0816315742788191038a02c43a585f70bea48cc2a185952d1a0f7c05791a0807306442d6830f007101a6034829f053a3982034ce5505463cf202fc2811c9613fc743400985320a3478a84ff1fa900161858f052ae20024006806916c6062402f800507120cec5ec8af921b60bdc00685ad0b3a255407281a7003e02e403680b502be436489e40b9803219c2034c009001a017c00285c106ba55c410f80b91e0900261b08b77000a2d9402f8361000a01a40048069000a04b406f4069800a01a409b812d842a04b209bc00500be1cfc03485e3026e05ac02f8b4082d7560c88f87990b3622d4b518a1703d104b61ae869280d3017c2e08069043e55c2034d39b00be0d840028019032204b4034835d03da165c2cc816b00c904b60c8873f0a9e1d940c4805f033e22d446091150f321ff4951879712b625745a783470d6a1aec0f684b1059e0b245a490db01ca04b4537806d168e0f3c85f419f8322153c82d85c72d46585caa080650b2e126c0e38b9b12fe25f42ae83b1175d037e02f8361000a178c06f41898032017c1b080051e9105ae6db816a80bf001400c83b706be42040cf805f041e082c0c48b5f157e0694527418986be42041db8b7306be06640028189040e07640d3c01915bd062602f820f033e0edc2e080e503120f84547854f09320cd48ac418981ca017c105835f21020edc00285c1059e5acc08781a703122b420d3c19906be0bfc3a2809721b60bdc0cf81ed2de60edc002801920a6351c45a806d066a0964ab18b9f0c42434c0c380f280bf00141af93d500bd04de5a78acf2aaa2e0a06fcb8515a22f0c4ee8b510eca447caf9859b122a2e9c8ad879b26f22ec2004c9dd14be2f145a88981079a447cb3a87bf0b360022068cf2d050236ba002c35b0616006400281a700ca003400280d106160d541c6968b0bc6006417b82e305ca43045b98b7701be09dc09b95630c42091c00b8d93025e572c072810111fe2db209bc141026e1c8c9f640df86160d541c6876f0bc6502c06f82c105861e4408086772391069eaad8da8800b03441858355071a0854b45801906f6069c0028259046e04dc16041a7861603446ca83550ede069c006896705ee0964171808502cd069e1858355071a08541c7968b034e08de17b955b04b209dc1718f0127d9086e10d8293053e3d7210dcf3305363cf20d3c5ad0656446c7cc82e30f021f24ac9416585464072068c5c101a2069c1858165043e53fa0d3d51b01a30d54840821b0616) (ReplayFast.packedGroup 6 0x35403b41bd8b1a161c2c980a328aa06ac0de4519ada201da287c01900ee143c28c40d98d22036417080a5066115d600a8281050e36422b5c56b014a084a2b4c5a90f21159e14c829b1d79151e72c829b1cc1147e28f851b8a360a641408de28a3f151c14c828d0a3d151e72682811d06068472545399bda3ad473f863d1d7d148eace90ea8a3f3f440d08f148a3737941468e128633146c18c90128a370a0414d8fec8a33019402fc05f05320a6c7598ec309fe393a004c0091d1d017e54282a31f190026004805f1f19140e00e828f1fba3f443a98fd889e7034c07841078032086c03b402b803201dc7cc8e69014a37fc6d88d3701c200ac026821b026604fc2798107053654cc85380051929041e00c80771cd23e6405280e1009a36c405981071f72383c7de83eb06163ecc0d08b0515fe2bf42528d610cce07a2279c01900ee086c27982932a663c6c773900b1c3e186402c83eb0a063fd41c5901c8a070684a62807489e7006414f8076820f39cc8a28f0e802f005c08341a5802e06920b5c01702d5061e00b818684cb005c13241cf802e073a273c0172471070600b81c0819f005c06740f3802e03ca082c01702090fd600b83f484ff005c13f44e1802e1f7a07dc01701f5137e00b880085bb005c16e4381802e0e02268c0170d7d133600b894c897b005c3184021802e008225bc0170bbd12ce00b869888ff005c8b8446b802e21c2234c0170d29111e00b89788887005c3a04441802e45fa03dc01700f510f600b9328886f005c3c94435802e1a6a212c0172409108600b93ec8837005c34b43f9802e49c21f2c0170a35059e00b816687c3005ca8f43df802e56b21e8c01719d90f3e00b966e879b005cad443b7802e364a1d9c01711f50b8600b82e081e3005c07843b1802e427a1d0c01727050e7e00b920c873b005c8c84397802e428a1b4c01711c50d9600b906686b7005c831433d802e1812014c01700510cd61408fee803b404c00e8ff4865b0cb4149829f20250cb67e0829b1f510c861408e0486330a3c7ec42ffa0260a8c74d42f9851e0a6c7eb42f3803239e403b42ef8a7e14bc914426d84da01da173cbf9004a2d1a16bc7e119a2338424a8cee856b14cc29c87dc801b32c40068b74855f3b2475a84ff1ca507f69f0891f03fa418214ac7e9060d0a0e14a8283055e124424d8d0c855f251c14ad523052a126424e8aa8852b548c55384b11a0d0a0e68987a9094e3422135c52d0a7a10442278412849b3f6414c8e88848b1aa403b4237804a260210cc2330462110488d807684270abc7cc80768143028412689bf003201dc19d896283d307a45b982131e090856b6c80768427009463e82130f8232ba109c00503d331f40128b7282a715fc9f140ff802e08cc9d540dd97b6193c63f4097842a31ec0128b7080f354745b8951d004a31ec00c807706764754635402784c24f5c12c4017804e0014013801713bd009e4b380251395008e3898e78802f254400b401d8ea6406a00bc967004a272c4b38017001a277a00bc097073a005c01380230bea17b400e821301fe12e425f866901ba260c03c897312e251c41d2815281bb086404b80ff0972084c01281e9142a03745134219812e03fc25c82131c920a0c06e893083d3084c23c8025012e03fc25c882f097e0e740f48a251422287c05e83a50f823ad20f4c025012e03fc25f84b9042607a45018a1901bb1f0406e41e9804a17b42fa8213012e03fc25f8669097220bc1ce865102a6536c00c80770f8202ec75f41539efa173c81b40ff9c9203fc391847f057a08dc0a98991004a25720a9c2b50426392404b83a1073e2f5c0a9802503d226120a9ce4908fe03fc39182bd046e005c0138a15141a08642a4817502a508de00b8023003201dc3e080d91a99054e39180e512da0a0c10e82952516072c0b4818302a63c0a10cc2131c920e742fa85ed043226541418a110cd2280c32884af201240cc12294db00ee1ac471741e986f600941a6828303d2260c4bf890b1ff224f4257899512e1084e04b84c5046d03fe00b83a109e6008c16b801900ee084c07f80d905ce015449982ef2a0a09aa177c0551446006403b85fb0bda265c51986b32b410b9e002897a81ff006404b80170bf6009c1cf80230bda007407f85e309a2517435994cf04cd084e16b801900ee025c00b85fb004e008c2f6801d0b521f0410993b31372175ca6784b90d66362216bc96705ae283c17980970e4a0a0c2d48ea7004a28344fa82e705de0a52179c097002e0e84013860315ce420a177c16903a200945018cc9140a38bc35890e485cf009404b872505060e7400b80230ac20834b20865301b628149ae8a0285af01544b342b58ed258dc04b40dd812e16a421780170bf6008c2f68019276a1acc06e878f29ce1a1413342b39c3e0fb480242959296009449e4283923600944964273853e3ec2135c33b13f9099e74582b300ed09163fc82cf059a24b20adc15b1fbe0a3c80e42378daa11fa0f4c96d12360b444bf41d98552491a0e3c455188d069e15a8e6700ed041e265855f0b72424c84783d50dba1b64083937d0c0a13d43a2854311f602341d995fa834b0d9c0f69172833f1b748394077833e01dc612419f96aa00940028c1a83130c5c7a5416b84ee12ca048c0910161056e140829b1fe104de432868d025b)) (q (ReplayFast.packedGroup 6 0x1843de802506f609d45d38379058f56d43b783a5058d0e662a581db068f0c1439f806102261ef413a85a909de1dbcb9d82cb0f1a1cac85c8347065e430473c41d3804a2db20b1c3a50eb9018603081630f7a137448185d9004a0dec13a9183238e56d41738a3b0cda40d424586c7169101860b185b300c2079c01287bd09ba240c2ec8acd04ea2b241bd91c72b6a2b1c1d2903509161b1c5654163804a2942030c7bd06f64afcac1872b00c2455451f40618e7e0d34aa788f52a96192c1828183100a506c3e5806d06f61ef40f3819d23ce16d401284dd0e3a1ad43ce8911122a208c3dc95b3242e0f241cc806107ce074c9b7896f02c62e5a2d9c02514be16cc8e38b9c8b67009413a87bd0bb2137448185b303ce0dec2f386c71761179e0128ba7074a0f8c24585e6858f190c1659006822f0b1c08b887a8f97060c1a6954f2cb9179e4849034856f39a415b44358bce43d421a82430425190632087cc8f8f1b5424247aba242381a3cbc01505020a3c6e445e78be6179c87a47738f5638621bcc37919a9177e2a990b68ad32eac24b8b9680d701ac014429f853e364414d8d96853f0a4c14f8dc8823f15a408f8e3b024a3b3208fc11f28c1046e3b98f591da6046c700427f84fe018c3cb85de8f73060c2ab96fd242d177e2ef8df08f4f131436a87a70f7a12123c9c27f0472177c3c98df08b971ee4805427f84fe172a3e1c7c305360a7c70347c39c3e0a4c70747b9853e3e9a3d6c2931f6d1eae1498e088f530a4c7da416d8f520a640b647a78202043c15c87a68f5305b414e8f328f4f1ef49ca85e48f4b1a4c153452b9d720a6c74c4485890a120c295939e8f37171c233433385c20cca3cbc7931ab6018a32acb9100aa33c2039c22b107622ac41c87eb0c6e016c30683ed0c7a1954ad080728f2b37146e385948f27356c4cd47678a9e1d4c8b2943e8ebb122c81a472d86860cec19b8b668e4b397c14e8f388a27432445a8821112e563428992648e0306c411345c38b7e170a2efc11f0232379213fc11d04fd172e7218127131d114e229905886031d2418045699eb2397c08b8ed289e713cc54c8501895207a2279c4a7094a2a6a26fc39d2c3d0ee637184a50932037c1dc42d785ae338424e8a9885af12c424c8a96815b0b5c01280ac87730ee424c8cd687f305bc0144379804a2e7218ec05516cd00c6018831c868714045b24341868600941a0427f9ab6390c08a8e988197001c1bc80fd20da08c42d7876909e603542e485c70482090c1338bb704de1cd421084df07f200a413f8591215e032a279c0070ed216bc36d823109e61e443158bb7048e1a7c39380c904ce1f442fa44f3800e1da42d7837901fa08c42df836509ea18ec3ae84452a0a0d8e07182c08197001c1bc80fd0462032422f8465027e0ec2003c0cb000e0d8a26ac6110f49001e00380cb08c31afc0258d4c86c7171c06a82668197001c2d780fd06c6032a1fac1db06da4eea1b1c6bf002246b405c40cb800e171c62683c4800f08c4003820f06c60fd42798dee815b02b45d68495173102b6255849917290246380946f0b95001e00385af01225ad43e240918122001c05687c48163032c2e540ad8b5e084426985d30a5e4474056877d016227fc23040b18a5e164457440ad815a134c23381530d3e15a2056c5c70e59024600390e124261f12028c05101221bcc05840078ece1c9411880fd09aa1d742ef800709be03540a38255015a0aec13347678d4e1d9c342965e8ecf1a1426a86a70b5e054c3b1c69f0f211d760258045028d1d3e342845e88c316fc9e582310052110402984608a470e7c13ec35b0f2106f613e81bc81b309f406c40b984fa148a013c27d004d01de05c80768e8309f4570441f883e01da132c26500ed1cee13e8da68e5f09f48e1472d9a4201da067c0cf00ed127e24f80768033006403b4181830201da22cc27d08b10ef613e83bc8e4b21fc03b455584fa15520d5c27d03551c8e13e8db0813b09f404e41e184fa078238dc8eb00ed1c2e13e88f08de309f43ae44b584fa12d2377c27d1b6d1b5e13e92c88da709f43dc44e184fa1382216c42d00ed1b3e13e87aa886310c403b4381870201da145c28b00ed1b2665580768d8b3f8403b446988d201da361d19300ed06a613e81a88d8309f494846bf84fa44c235ec27d1f351ae613e8fe28d6f09f489146b384fa43ca358c27d219d1abe13e870a8d5709f444a46a984fa515234fc27d1add04c613e81308d3709f46d4469984fa367a34bc27d0fc5038e13e80e28d2b09f461d469384fa567221ac43500ed1a4613e92fe8d0b09f49204675a4b601da339d72100ed19c613e96728cd309f4669466384fa1a1232cc27d18b119369e78076876b09f41da4647a77a01da321c9fb00ed18ee13e958a8c6709f4ad8463184fa4962303c27d2b4d0f361e680768c0b09f4aa2460384fa4d222fdc27d18bd17de13e8d368beb09f486a45efa11601da1adc35b00ed17b634f807685570aac03b4241848201da123c27d048d0a96152807685530aa403b40d781ae01da153c2a700ed09c6138807684df09bc03b45df8d5601da070c27d01c109ee13e827a856f0adc03b45dd8d5e01da121c24300ed0ab615680768b932c9403b45c78d6201da2e1c1992465073e0e780768b6351a439b94fc8af3105c2c791f481ab) (q (ReplayFast.packedGroup 6 0x2db2030c025004e294400b876900f62d041bd8343069259d4b1b8b6c804f005c012802725762dc2013c02500f60dec5a085c116ea02dca8d8017804a005c5bb807b16820dec5ba80612c922b0408b8b6926160224528808f061e17043e280a109a2261c01383430cc2199488f82650b322dba08bc025011229445bb807b002e01840f48b4116ea592456080a109563bc42688b648113009400b8b7700f62d041bd806103d217043e2834d02261454111962f16c9005e0128b7100c207a45bb807b1682005c5b6879f0d76294403c8ac12c1e23d44028b75004a01ec5a0818300c207a45bb834d12164afcac1873f1c16552c2158c3d059a1cac5b2806d0c96057c5b4884b042a097426c9317081d005e0128b7100c207a403d8b4116ee0d34050837b022e2944168808906861e64431887911ca0e141818b75121648fc4618ac102fe14840728561050a07140b386b503122dac00b8b69217e12bc0368a34831312a4ae286ff16b62da20b3cb7503d24d5c8438b6b16d21d5c94c8a34811300943b7818903261ad45ba806103d2009452882d100f62d045bb834d12162b041b3830f072a522c17b853d05c641cc0b38b6b2e76022425480bf140e1074756419383121dbc03081e9004a2944168807b168216a45bb834d014253c48da88e5060628845b5842316ea242c56083672ab6522c0c88bcb03da5904299836508fe0324397418980c207a40128a5105a209b42d4802516ee01ec5a080a116ea242c5608561072a0d9c187948b0bde0bdc1e682e1083e1b0a08bc02500c207a45bb807b168201e45608b751216560c1668b6504da0d9c68e4061804a2ddc03d8b4101420dec08b834300c22dc4778911f0b3616645b58b6f16ea59244618ac101ca0eac5b4849325122db2030c02500f62d041bd827500c2471c5b5811316d2179496a8b6c822f009403d8b4116ee0d341bd811716e209d40308b6b022617942778a4b16d9045e0128b77004a062445a905b16de045c56080a10ede2dd44fb94450b361ddc00084b316d50626012807b12522d0208bc02500f62d040ce811716e259245ba411780f60dec3de91e7022d04ae31184bc80f700940c981e904022ddc0c491ad01ca01ec52882d1290a2db424e86bb13621fd4472812b0dfa02cc151868b0c99080683c818984024bec03d818906f6089ca8d820186f60d0c0c981e9004a01ec5288b7704022dc4258848a840300941bd834316ee064c0f4807b14a20b441b9820120da0b2c9088b7485970dcc18187a084030dec1a1802516ee1d941a5819303d2062403d8a5105a20dcc0cc85bf03ea043c5b6849d0d763ddc71585a9060636ec0f690a48313009403d8a51032607a41b9819906f643ec102834301ca043c5b6849d03122ddc1a58f210d765afc48988b5112e11cc93493c30aca2da45b5886f243e2dc20c4c19906e608042c9837b21f60d0c102819303d2009403d8a5105a24b7415e81891ea901eeb95802500f62ddc1bd90950686064c0f4821104122dc45608551059622d488a84308597028450b943f088501ee0c992e303d20dcc1bd807b059a41e4b9b83c503461604219407ba12a00943b4819325c64b7435a81e906e60664050837b0dbe03f4b9b83c503462db45b88581093222f403d82c105961a2c15386f90c960972219c02516e2064c0f4876925ba1b7c5b684990d6a22f41b986fd0d160b2e0cc830121b21e420c9c02503264ae45bb419386e600940c98b71238e09d43de806116d210cc0898ac1022e42b40378e2906fe38820c9c02503320dec2e082cb032634645b24193804a064c5b682cb087a29440508491091a124c221cb6b08862da2248c025091510f601285c106f6044c24d822721f61242165c02503262db49718a51093615a48d680e503b60dcc012819316da126c0cc80a10ede4eec28c84c916ea0b8c1658b6b2d4610f48d986a7118237d43fe90c1025602cc15b4569804a0dec24844c9a35a478c36244918686122eb528b7483270dcc012849116ee064c2458b7083271ef4219819289231da436892dc891700948428b6909922944b0b88b5222a0deca428343086354345ba41938f7a1314481811681e344740c9842080f7021403d80f082d708cc0b540358ede00d21f3c6b10031002e245800a812f085c04b4197832e4c8a1ccc0a1073d0e5e3388018855b446c156437986ce5a2c1cb832f0ef20d1e172833c866f08d4393833c85bb0064218409d813a5cea16cc4f70d2d0b1e3b482dc83a7587498b9337056d045e08b8061098a044c3de837b11360486262810f0f8d045e0e98061022600941bd82750242087408b82c715920b6455e42c7a38e01840128275058e2e4c5a3856f174d0b1e8e380610f7a0dec13a82c714760b66277834d14950b1e2488f89004a56dc8e282d90cda3dfa08bc0610242074c8e387bd004a09d419b811715922b1c56192d5157904860e991c700c21ef40128275058e0cdc08b8ac9158e2b4456184910b3e154c1d295b52a1a243c488888110fa4244b3e8121200d045e8e387bd004a09d4ada8b6b00c21ef40128b69074a01bc08b9006866f00945dc8c93172e15a45668b7f0e7e155c20c83cb060a1d941a5833725d2480412294d6858f00940ed82c717722b342ab8346858f471c03087bd004a09d41bc839915920b1c5634379a38e) (ReplayFast.packedGroup 6 0x188427884f5007900fe57a802f09ea13c4298852704aa102c09e973b048600f639c803e805f00bc26084cb099e0f8c2c484f70a6214cc2bd8527018e11940ba8411008a020404a808304a2005407f82490c9200f42c685350576517c1c64175810200543308248818f130422a802f099e1ffc3cb409f802a020614682811a9500be2c4857b005e171c232402f846213dc29885350a4e033c01780810822027c129909c813f13c427b944c805f0a9400a82ab0032130426584cf085e0f8c27884f7044e59dc01e8d811aee357c6968611005e0ea43f788d909a900f61138d77085e08c427884f7008a09540ba8d7d1abe183401e83a910d6437c24880c705561ffc4568d81002a35c404f8d58818f35dc21785890af6119469f82a7002a078c06344918922126a260c5310a4e103412a840a897b01945908025159912ee27893e68967018457d449b9a7e0a646b8449189221ffc00a82811ae112466b482931ae111cea80840d0a7e40c21c2c2991fed0d2e1cf80e2849b0a341264263894a12c452b425b85323a420f8c34b03e103d600c80f5070a098c239825a89173a441408e8684b70c2c8d3825a8327064c744425b80320e1413180f504b611ce1c48d4c88870a0474686ed1d11096e00c838504b61a44161443d86963a5221acd4b0526350a1c2c67d04b60e12219c0191cee39c43a98e79071610c6218829d05323e8a218ce93052639aa1c2c0190bc65b2212dc2630c4e186c1c2838b04b510ae14c841f0dd60a747d6441f853a3e9a1c2c627083d098e00c8263070a51d407a816c87cf0a4c736438584c619f41f380110d420e143df841f81ea0bca20ec77f1f250e16123801884c7006407a82ad1a9a04c631387850f02091c1568019285e014c027800900c903d600c973b04c604f43918131012603d2098c01915ea3e7207ac01904c60104b9d8dff027604f409891670d721af43a680f50b7614c41c295ba8263006413181310e46107438282c4883b0064131872315ea176a131c5e30032098c31386910032012c36094730589098e00c85e30616107433e96c90c36098a20ec0192e7637fc35e8d8f0aea0fdc3c2877d0f0205941c286ab2b26083c026839687ef176c00c43f3891e3252190c7ab05260c821e2cd9b0526373a190c3211c0d0ec678682811e150eae31d874e81eb12242aa842101ea03343a6434b85320a0474241e183c21f720b2c0190aea0ab46c7821306e60d2c0b28c8703d9059600c816506e61f0410f43a78efa1f721cbc2ad00320194b3b839686970d2c00c43979f423bf21c2c7850efa06a21b9c019055a05941c5813b04b10d2e1c5816481b31dbc06c4349a7aa04141d842cd87e20fac758417b859a05ec24e8bac867335dc6af84ff1b0d04361ee810d09010c7618e84950956327a18ecc8909323212166c17b14b50b2e7a682871e7101ae29a853109ee01aa142d21f2e75080614196a683db5cec46f845d0efa41420f3c6230d21074e73a82931d3d064e1408e9a830701845b340898bc602220b3c67d072d0596068816505320a4c1408f3115ea395a0b2cf4b051a0a1c72c8af51e65058e23085da8253022400c87bf0bb5045e0b6801881d702940d540dd82ca3a8a044c0a101ba0d0c1b3808904da060a044c061011231d435380dd06861dbc2d787910e5603ac6408c7f0e7e09d463d854f16ce22c445c88890eaa192c9c383030cd103ae030808910d231d206ec061011231d413a8c7b16ce01545ed859d223e21a4640408981ba018404487bd18f502260308089063a2f6a044c0eb0112039436a859b00c24ae4640911f2b960d0a044c1e7011223b446087fd094e1704089806116ce088c05e89552d7604a457d815f00da4d8a075c08911da22d40308c770fae2d9a06ec08900c22d9c06e8c7b00aa2f6c0e5811718ee03ac0b18c751a6a144c28b937282c701845b380dd18f601545ed859d2572320488f91110685045e044811301ba01845b38c7b00aa088c08b8c7509764bc48a88c72822f022408980dd00c22d9c63d80550446129c08b84c11f11045e0308b67011202f406e8c7b094e1b5402a8bdb0396167463988b3116a22dc8648881022e0f2429081eb01ca121c2be8578822f01845b3808901ba31ec02a859d18e622cc45c887d0a9a02f42538113044610bc08986e31cca3e5cb9d82451f2a1c5c7b0866b0c960fcc1d390fe81bb01845b3808904ea31d405e80dd098a1b54481972d18f231cc23684a30e8503768e3806118ee09d463a8b6718e603742b0811723da2f6a08bc3cb011229b482f8a2d00da057c0bf961881bb01846398c7716ce022413a8c75017a044c57d806f10f60ce463c408980c2178c0b18c7b022e02245b3805501b9058e08b92270111045e04485e300c2045c0b18c7b012e084405081670686062613683670307191c172843482cf018463f8bdb15f6560c64087690c85058e2f1806116ce01545ed8163068647f495c8c8082c7178c030808916ce01542e082210142134208bc5e3022e01845b38c7b00aa08842f1808901421344396411780c2178c5b3808909ba09d48c182170f7a471c63a83f70d8e31cc0e9825f02c631da044ca5100c229f400c833b21a229ea03dc67d2d910186012806116e24aec00b4061804a009c528801700f62d0403087690e9255ecacb86b52c76))))) (q (q (q (ReplayFast.packedGroup 6 0x6f6076802b02ca06f40dfc01909de03d42d584f108b611246a2877d0b2906f6076802b01ea16ac899811707160e2486d4117805603d407680bb0032045c22d816c822f16ac28881590f9205b2076c02b01da045c0de838d1b860d7c0b241bd805603d408b845b089a11740768065017600640de8165109e0ca4277841505b21654b3b8338837b0e1c01580f5022e116c226845d01da02ec00c93d5072e13bc4278329123d045e08b80ed81761f040158389071606f40df801900ca05dc0028b71160a05a4076873c837f006427780f5109e029419482b5037e087c0698286861b0c742354287846a0ecca6941bf81ea0064277884f06520ad4226845d0b7e40fc2ca41bd80ca02ec3e0801902ca0ab410786992cee11ac0028b71150e2c140b482cf07620a1c78a40bb80561e1405d400d8866003205dc02b0efa00ac07a81bd037e00646a281e30f82114c8d18dff000a0064543846b16e2327c16780bb093a3a620dfc02b037a03d4226830d109e02941948529074e1f7429d81be874f14d40dfcdff003206ac36b81bf0716070a186c0f5037a00646c78575074d06f66ff80190b0213bc0b282ad04160c340de44ef8b26161c2c68581064e038a015c2b700321f042b585af00565cea18fc1710aba0c7a273c0450c750ea630683a889c7108412e44df80aa2e2a26ac6e51d3d134673e8eb31bd601ce01980728993134c481448b958a015459143f987f207444f143f98d4a2d0a0b8c17107f10c061bb8300890f30b413c416bae0a068c0b5447f95461294173430183320c02235c08903d10b5e14c829b1d8905ee0bd802505ad10ee63b849d14f9109e370805087530fb431b83a90cad109634f8266883f01440f443e18c7a3f2a1eec0af21790f2615c82bd18a90e5605e85a319922a441d288a4869314144519710836308c41198212831b581c2ca416f971e2e1c2478b88820b2c1c58f848f1639040e2e5829b05263ef203cc41f1d3101a63c8878d084a1f1202ec781056d00862d2808903d2060c0108c7700ba477453e849d00f231d40348bdb041a0e5203cc5a52b1e156427880a10b72487c2658e11075e44ec0b781b1035a103c1f086410c3a109c1cc89cc80d3168c05e905f0fae057c44387ba80bb01740108c7718e60f2c04481e9092a16942e080790f6a31fc52a8a7d1902154c39f90f90d76040c44485710eca1d5493a96150685017601080a10ab2169404485d12d86138c2d285b1212e00041cf83650f1d00860c1908d14fa04145ed81cb011207a463f802118ea12a42d180bd031a0174a6a850d07461cac034834918e6154c92985df0eaa207c44588e70792148447e843b03d642d420b915c8693008463a808903d20174a6a83a3211a29f405081830b4601a4aa4850d0e6a156405e84a90b4a16e425f960b0f021dec1e38eb70742069e138826680d30224325965514a90176044805d036201a432590ed14a901a60c1810517b6072c0108c75211a29f40af91a9102a222402e81b118fe0634034872b06121d54afd855318e5063639f8b1a80d305bc0508171211a29f40c1802118ea02f40828bdb011207a425481cb02be46a440b84e7111a168c2ac85a50b7253f4b3f83a3190210ec0c684172106438a010c0a1011231fc02e810517b615642d284f10b7212e46fa8b7b00d21ed46398a551902154c85581a7109658f40b7802909221b6436e839f00421cb42e441a781421cac3bd967108fe0d0a034ce11075e06c4afd405da11a29f40c185592c8231d42d2950f289204145ed81cb011216e43da805d190229540c691a902be14344fc878100d21b220c6c08903d231d453e84f10142204440b879911d20d0c50e81910eee07143b7826d06b60f1c0d34105a11a02842ac85a5041a0634a8796412ab24da463a968d069241340b7810500525b8c1ee8591090e0aec02e82ac872b060c2e0807914fa02f42d1805d18fe51243da8c81085e388c244808903d231dc27184190d7646ec447839502be417c5ed846b110e10fc34586c888d702240f491151362253c072950306850e5620c8183017a168c21784890ab21694a6a83a3125e10ec8a788870fae2f6a02ec5c100f229f40c1842f1c4615642d2808903d250ac02e8c7709c602541ca914f2a4a2f6c0bf9354872b29f40c1842f0142057c82f8bdb08d65b8cb7387f080bb156434d85a5048650ac2e080a100f251242dc86532d1a206c0b787810ef60f1c1ca805c84b7096c24544c1808a1cc2248c4e720a910d63b78662882324dc096440d8b26038a13cc23304f2137a1d4c3ed119a233c43687eb2d3202fc3fb43819c7e0a0471e41e18e8215d40f041e3886a0a6414e8d9083ab1a0c33b8212810307543b285772ae500be04084f1005e18b49f3417583c6060a063c21d259e0882040c02f0d0a13c498b858b0b91010e0218d530536352a021c2990546372201ec71128e900be2788527007a010c0408045005e196431d809500be143c12f818280bb00a41378266805f00f40218019010200bc2788095012601844c5818318ea241402e8d3a8103031c2938531082218842068043007a00bc27a84f10a6a091c0408a2f0cce005484e873928ea017c12f8b6e818f149c29884110c4213d427887390b1615ec3c88527046213d41c0403f8442136410e403d95ea14c4293803f0822) (ReplayFast.packedGroup 6 0x12ac0ed87750b7a2ec41e5830d0b5e081c2ca841708de303423842078a6a14cc103926b18a90c360028bb103de24d43ba85bd174e2ac421c8f93177107be43481ef174e1ad4368880a85f70c4c480412bacfe16a43da812b07a50bce00284f505e50bde3da871a85e700146394227800a089a16fc041008a0ada16cc58103b6038a10fc005044205b20e6c0050226089c200419f800a1044253885082eb0f6c0cf4171800a2e1c02a812c82c700147a884a50956144a056c005015a07a2015c02b00bb017473c40f5800a088c08340b981720a6c76086ed1d7902e617f82d91d3900ae002862b04321964008802b017216ac39d84b50a5a14bc07a87810f8a1cd46ef80c881eb001406e87a51a3208847b082991cc902e63428659008a10bc07a810d000a17ec342802b0b5e196400880f5017201145ea872707ea17cc834825302c63994110822305de38e20b1c005053205d478f410d865214e414c8e2107c2405a07ac685005616bc315878108ca032439c80d9800a1c9c3e2836f257900ae0b1878104cd004e1188233002d00160028a6b00260ce2006cec305363a82002c02b001a29ac0028357188604ecab1402b801a29ac0028357188604cc19c82f705820b2434194730e1204bc31f908f06c21b8200cc42703d1003600c80d9043e5b5c0e6802b01121f04002968b06564af43b793bb015e504417980f50cfa1ab43c082fb021a0424006410d8a1a0b7c1da8171089e0434186807885f7087c00c81cd01b200ac3e0800506564eec057838b03560962179c21f2dae1f0400280d9005607349dd9411065602bc1c58019056e1b5c0d582fa843f036400c8e7901b2006410580f5089a11745358005043e1ab4a8284bb22a5087e53582f32dae0c4410f42f385e60364105801885e70c8c06c82f286470c8c06c83f68647370c1c741e183c2567a190c2d71d450c2e3bf859481b303640e68f0481b303649ca42f784a60e3a06cc0d90f82001206cc2f7009608c406c801885ef1f04009416789ca0c82032c2a305324062009c30b0032019431d801100260e3c0b3816280270c2c03281cd00260bda032c00504ce0c2c032832706460bda032c0050ede00643428355065e0d944b2806486cb556c34d406580320194860805e8677083c70f432185060472039c07305320a6c1cb407385fe01cc1518e1f284a3f241d49004823b0474151852a823b402c14c8eb8800b0474002801884e751cc105c3a703c30a6c13941cd87125b5a0b2c02500aa3382084c4372915005e084801701120d940f087c4802f1534084816503c2060c396876f002e522425985b906ca028415682130aea02cc226845b01a61e043ee950529fa0b845ed8c7920960c0c6ca41658a9a16e41b2846b021207842d782ad042615d422a845b0efa41447ce8017035629f421d95fb08ed04262a681090bb50016535833b000a31aa08ec00516e104261b586a703d229ac1bd854d0b5e1e041b996d702ca1df46c782ad09a215d436b820b0fba115422d81ab2b2607344c581f51f3a0c84167811d02110dae7cc854c83c307843db83658bb615320f0c4fd06ca0ab42a682130ed213442de81e124ae10ca1b2c0a1055a1534109876909a2034c1d984fd0d5a15d42de87dd07be0dacb10832b03ba0b941b2863f09c50f7e10987691b46176c3c0914307bd13f62a696090e59079e3b487b503ce13f2281c18300c2140a2a6c5c7042508de11b8a12845b0c5c11640bb89de02ea2a3cfbf202114a680382811fc9145e80882811fd514562d483d2866f187419b4513804a2e4a288c13d291a0ada0f3d27b0b5244a491381e707a5143ea39821a87cb1dd42d487b522520f4c31183e48a07015463d44f5804a060a270ce07053a379203cc07905260a6473744d5844605b2268c0a50146363c2ba87dc888713d42ba82330cfa0cf221ec5ad1f2614a439d8d8e8867088c7cf43b78c3a138419b832e8763088c10d43a79f860a4c80e438b87165b5a1cbc4d11d7906ce0d98226871b115c6fe43878c1219bc31b94bd108103262fa868501921194052860480e7379474b8e9b00e639ea1c0c5f30bd60e7c2e4435f8a5a4d121aed50504390ce678296d707163c141ae802b05ed037616b80dc866b0a6475f4329a00e0a6475a431d9f1e1bcc7b042d98546135215ac7350e6e0cf2143d2bd0be9093614c8dea841f0a6c1518de483e3140c14d833483db0e041468ede837f3f5c1468e98837b0a642214193849a064a0d2c04b03d9041e0838299051a3d2a098c1311eba0a6473041318546151a085d317243e4382009c01315ea00aa084ceeb1dc213fc765401381ea00640158685046a189c3be810909de04c43c0863302160c2c03281bd037e18d4211863b008a004c3df87b703d21f044af8005034a0edcab18191025e0c345b88c9f19662c140b48f28837f114c29a81a4837b06f414c8d3d1aaa13fc6a741bd9ac6373427f8dbe826300640158109022f1a4c008863a82130064098802a820f395c1408e5881db07c421e402b805601740158781020e00641c583890d2902ee42783290fb900ae01580f5003203b427885ab022e0e240de85bf041e02ec156845b2b26012435491330c06164c94b40bb822e06f4107838b071200ac07a80ed227616ac05d801909de06fc28891330a5e081c08492b104b1)) (q (ReplayFast.packedGroup 6 0x9446f640758b5a16bc03a8ea31d7603746a68e790f0e00f498b94751d923afc75a87070c160594763839b04a237b473f83ed00b648f4a4b94ae80eb0dec03085a90b5a16bc3c282b7023a11dc98b808909d2104414d8074852b1d4c0b240759d2e158c1f1819d012a3794980803304a63a4c73d805b052a01d2208c78508223a72186ceaf1bce3adc17cc40f08d90b5e17c8fe883c34cb450d815f0e5607820ffc19903fd0abe2d485ad0196057c0c18025061a0154b5c8a428197032c0c185ad004a2b72065c0cb03c316b42d781e10f0a0adc98b805e83c339e498b82ae819716bc3c3878323ee078406582d68a5704cc133451380da050a281c12b02c912fe25f82f289fb085c1bd40cf819e330a001cc550412000a14ec299053a3e9227ac3b908d513ce48e8e0289c73d847c486f71f1d137e254849d173d07560ea8213146217e42fe85f107be0d6a26ac17d004a2af2266cf831f0a1ba47ac442783d204ac21343b18ca205920edc1db076113162d784bb053e06c445f84c5099905862d48160898b040c3e183eb05e6198420744bbaa660a6ca9982931f7112d61f883e91c5a0a3c70a42b38566404a259d00107da4022258c7b1041112ae15682b70efa038a253c1fb2361123e2e78208887b1abc1cf843c862b0ee4096848f062a00945d6406b80d62462249c37b08230b3c0f443ab8b060eaa0bec41102f9032ea39815a81870ab431382190d3a051c0a682ef2432094c20d839d0c66427411080c301961ec2248c21908ae097402982e0891b051c15e871c825f19f430d8219073a09e41e4812f028e122e30d8711099e5b22242c5af086a1e4223fd341041111de113813088e31bc423844759a8a1652238d0e304b90e2e1c58adc823f052408f837a8287050c3f8837a85131734144407b8e1e186c03d446f9c46042a236c3ed05e50fde3af919e87a70f54179437b80c20fda1abcf2506f50d562af82f286730f4c1aa833909620d5a232c2bd0559117618e802516910e9eac6848d283222da092c3a709462e94012835682334c0c22e8119024a3bb222eccff1de90c8e5d98025064504862af840a81b71e9c06d8121042510ee106963e83671c6415e8266800b00140d943b1800a0ec221cc0050f5d10ce00284d4884f001423f441b800a241a1aec00506b905ae002816a87f300141fc4411800a122a204c0050875031e00280c682df00140b7403f800a00fa082c0050209100600284b280d30014034417b800a05ea010c00500410fde0028a7c830700140c143ef800a1bea1f0c0050e010f7e002872c85cf001417343db800a2a8a1e9c00509e50ee600283b8868700141a1412d800a04b209bc005026d0ed6002883c816f001405b43a9800a2412061c00501850e9e00288e0872f00143ac438f800a15b21c5c00508d90e260028408870b00141f7437b800a21121bbc00511350dce00289b486e3001461f436b800a52e21b2c0050d01088e002822284430014110421d800a0872112c00504490d8e002894886c3001466b4359800a31d21abc00519b90d560028cda8673001454a432b800a2e22193c00518ed0c8e0028ce6863b00145fd4315800a3382188c00516410c360028ce8860b00145044301800a2c8a17dc005164d0b8e0028b8c846f00145c3422f800a31ea114c00515f5082600287c4840f00145ff41a1800a2f6a0bec00515b505e60028c8082c31ef43c740db8f4e1b54162827502421e9c13386d5098a08c40258491003e040406d4121898a05843878703090a040409041618f7a4e820a7c51b07da096a08ac6bf048903a61c2839a81cf084c0528434813b13c401790e0813300140b880e905e5002e00597190dca228201dc0051eda01840c184b300763c240bb94490a0631ec5ed85510b3a23cc4aa80b50166039408a806d028629f201dc00501323d0403089c90966060c235822902be00ec48281a102c20d6463c8e032892140c63d8bdb12aa053c53e809d01ce05e20a7c13d01263e2425582f28133001404c815f08d6060c259835903422bd47018f9504aa0c7204cc00501423c240bb801b0a4a013ca248029029e05647b2822f0a0601840c184b318f627245ed85510b3a23cc8ec8955016a00b418a8059013205f2102c40f05e5080e0028b7d004a32ea0f7c09505e50006002951b00021f141324121800a1ef409085e483470d9c03e844706f21a8c505844105c64eea0b2c0050c0200140308b908257001432740b1800a219c10140ad800a4bec030865505e647040f486510ed202c418985bd06ee229c35a8993015a05941e5951b0346347c18085810b1a43648af868b2a7e49d44728419112205c423a85c901ca0d8a074c759074a137a062c0a1083502c683c800501d2031401282f3016228fc4c98b7d092e04ac6359479116a22e445d91c1112221f44748b83156630c2095c02512d204aa058c0e9004a02c44c98b7c816303a4062802503de0824561830505e64bec635855309260f2c05888b9111221f48e08b830ca245bc82e8a7683df4b94074802525f607bc62b8b7c83df03a4635802505e6124c05888b5112206641bb88a724d60812074d07901d105960028165171103a60028b7900aa4bec63540c5800a0094062823702562efa062c005004a0bcc17d80c503b603a4002837103de24d450b88b51122) (q (ReplayFast.packedGroup 6 0x42c060c00504261094060412b8cb2086a085c01f021604ac06681370d2610d457a814909ee077420a87dc829303340a484208257007c085804101c2076457a80051b1e15d4828877d0bb5042e044801f026e05c4a39867d02561d8417996c90c36042a0b8c01f029204dc05284350d26115435381e901a6052c15884f703ba1f74b4b8091812235ca0a4c0130d7104ae00f812b08b6212402686250d7203840ec80a701465a0426d843c82570014859801f0256186c09b80a50cfa1a4c21a848b02960af407c827915ea0294349867d0466186c897866108365b2411f94d1088e1f72095c01f025604de00f8af51f3d04ae207845528e60972085c9a702160a4c6fc83ed1e6d042e79d82931eb503c67dd82932011007e098868b02da0014078801f244e42cc0f381e905e60594328812b076a0434b3084d30216562431a845d082e125435d9510821b189ca3a96c90bd2064a00fcd410936041c00f816d0c4e139c0a182bd04f218ec027813704a604340449474821b05b431d8053085e1a9c104810c826f053413093210e22082401d401f82da086400280e30d261df43bf8011003e04dc1e740f182da189c10c80050b7e03f4b7d8149028609540228c6901e2001c29a853f0a821b4c324834b0589058e73c816504121d1c15b82f32bae194473840ad815a001a09ec1f503ee0da2058c5bf06e602c42068535245d04d609a830d051a385a09aceb7051a3f9a092c3b103d1037e00280c1a0fa0f7a05fc37b092e128c257812501b6037c1b040918b7216ec0308327093208ba03ac07508d613d41f9407589ea327a034c6070d5e18c41ea800521521204348870b0dbe163c3128623024201a202fc05f06f5007624e84a909be00941b0400580ea16b42d7801d262e00140608091017e0bcc09683e9019504b62b382fe812301d42d78005003a16b498b80c1025a0244a39813b01a104b6244840f05e60464a3984b50631030604880750b5a16bc00e9317000a16a412a80bf05e600340f480c10233032c1f580e98676083c12640cb81960a64151900481830954244804b28e608dc070870909ae5a0205fc01d012201d42d685af262e001424485a90afa44bc0f48165062a4cfc94f913f057a14ac213409180ea16b42d7801d262e001424485a90afe0decb9d809105e6037413380bf04aa09fc42681310446129c20d40bf86f60244179973b09124c5c23b8095081d01d62d7801d000a16a43c2807506f65cec04882f306f612246a6947527ca353415e8118812312b4251812c80eb00743c387850b5e00142c0807502ca024412a825101d102463138d4d28ea12240a3848d0156197c1bc87a480eb2bd400e403d891207a434884830629007600285a90b5e15f400e803d0f0a01d473c8133011207a418a929f001901d6b9d8e78807b00142d485af007a0dec044805f867214040f4802504c604b201ec01d000a16a42d7857d056e06c410986bd0d6e04cc09d80a500521f0c02684bb07d60bcc94f8315225e07a200ec21b000a12242d485af0f0a022473c85db2e761c8c0f4928d062900361798163094204b2002c00d016600f415b85ad0b5e4c5c006803d00ea02cc2d480dd000a1e0c09a8141016604c2002c00d016600f409880050b5e16b42d4800d007a02cc00e81e902264c5c1518299200a0cec0c18025018205c40968c93044215140ce8e31012100761bd8389017e2daa002c00d016616a401e80dd0f0616b42d7931700ea1c540b2813d05320a8c00e82b305e6136c1c48ba100be00147ae413d8166037438a82a30532094400e413581660e245d0805f07c204c201ec00d01661e143c38135007a39e409bc25504a203a40b241358f0a003405985ad0b5e4c5c73c403d801a1e140598e79001a0a643c28075016616bc8038135007a353209ac00d05321e1c3c28075016616a42d685af1a9a4084710901728ea0fb4179816509b65ac41bd83891742073427f91cb1ec101d600680750f0a0a648084075801a02cc08e400d8b5e003403a81350132003403a81350b5e1e140f041358b5e5cec2c0813f026a07fa03ac5af001a5cec0308075026e078409f813d040e08de139815a840f16bc2d6933705e6081c33e80892d922f3c27942078b5e16b499b973b0a52140c1c741e18a2e51cc2a341378f0a16bc006807500c202643c285af2e7616b409f80d1266e51cc1c584ba80eb16bc006973b00ea1e1404c813f0a1e034204cc10328e60b5a03ac00d0b5e5cec03a813d0e46145a03ac00d0b5e5cec03085a90b5a01d4025947301c2056c28b956b0d1604fc0b2812b040e290c1738bd1063901d6b9d85470416176c33e848b04b9003603085a90b5a16bc1cd8321056e1e0c98b800d019602640f480751d3a04dc346817105ce08dc64984ff2d7101d603a839b0b5a16bc08e80610b52165c14d82af171608dc17181e1271a0bcc45b84c31102142419542af873601d41cb82af02610e5e1cd85af0b5a16a403082b7262e032c04c81e906421e0c006859709f613fc1178055271a23cc46e88b705ce15cc44092ae81973a5c14d8eb2813316a40b285ad00ea0e6c08e84db1a020bcc03085af0b2e02641cb838f0b8a04ac45b80cb055e204c0af81e1293608da1cdc0750b5a16bc3c287871d76353473c803d262e51d475f8eb509b60594179839b07da) (ReplayFast.packedGroup 6 0x1940258781000600f41298255000e007c002806b00660024110805900f500260328007043200f4025877d07be00cc319809f1a921e0437780570012018456e405780a60b841c6403380d6001c001803d04a60954032801f00fa0884019863315d500ce001803d00d6007c003825500fa08840c786ef033a019430d805700961e04747851b013e352408990e104b6185401980710fce21b4042842f075a00240da95be810b192c086407d81ee2fc40cb8147015a54ea03dc06b000e027c6a4806500961df4001803d04aa086430d801f000a034433c96c908a602b434280c280d7001c032804b0f02000c01e825304aa186c00f8005042e091c02cc053009e50bc004851f0979012e0038d4d007a001c032800528ea012c015878d0ede0f7a025c00304aa001c00296c50992134c870814711f218d415c90c1050d00f60038e7900ca000c30d8007055a19f4b6480051a8a078c0f48219003e1df4071803d04b20c0c0258079028e039415e80fd0572040407c82790412173402c83a1088e0b94197405982ca192c17995bf0aa612540bf845d06461cfc3ad88f5219255340f5834d03960caa025c1e909a6133c0b1403d83c608640a08093010a01e417980fb092a0184193400780ca2bd4032803d000e0224357400788d6019400180070dc6575a01ec007003e04ec099813f00ca000c0028013019a1a9c22680d3002e07a442780912bae18fc0354007800619840328af5000e007c09d806508b60bbc35381e90006186c009839f007a04fc00b884f01221f74a3e8446800f0194001861b007a01640038af51b1e01eca68403d805e110a003c01f02660194001870b2b8e04fc30d800520a2001c9fc804b007a01ec38781d52d9100f6b628089007a151a02cc0650006186c3b680892d91001e00281a88007019400f8003027e04ec003876108b601343128953030a14dc1eb86b9000a0e7c0d44045881e0bcc02280590966386a02cc3e907e23862022c40f00fa0bca003c065003e000c09d813f15ea103c179800701e201141f58e1d05263832022c7ad2005001e20782f3000e1dcc1f887a90965001e1f483ed0471000e032801f00060ab4738867d008a0bcc73c800702821c4c02c807507da023c27040598c4a113cb64400780ca000c1568d45000a078c02c8e790efa038c02282f31ce201e41f48075000e051c08080f9092211c43a6408f85260a646f04075853a0f9c74b40078006019402c8e790f0239dc7388007052a10c2003c065055a351400281e31cf21df4071801f037202140034059808a0bcc0018e71019639e2022c09300060972003c2ad043e0db40b54003800e024c0038065008a353400184cf09b651d2001c075008a3534003848d06be051c15e81e90572000a022c00700ca016426d804480b301943c080070c4e007c0478139099e1b4ca3a851b0d0a096c019819307c6044c0f481bd03da016431d804f001221d44a0408f80ca01140034075800e019426c8045898218ea003c06505e6025c003804500ea1374353848d21c603240c94075808a001c04b806503d201d4269947501b2064a03ac2f31206059487086510131011604b82f300ca01140b2811503d201ce3288074800f023c04b82f300ca007c1108075244a001c87184e700e5023e04b82f30dde023c870807500e70ca41f6807281b30bcc8719475029d03460f9813c81971ef40924097812e0bcc0448124819304d41f4825a81730494179409785e6025c3428065003e173c273809981320a6403ed00900fa387204cc30d059a37a204bc193012e007c03286a7015a088437790e1224a139c33e862704c218ec1ef836b0412003ca258747049206ba04bc01f00ca064c273867d28ea1c4c0a380ab01fa09ec11086ef11a101f61f5900280eb0cd480b40739c420a646f6406580ea0264064806509b606ccae74065819601d4064809900fa007c00281e901ba0f8c04980e901a204e4261807301720a6403282a31dce5ab43f2883729523f22039c1e901a2122415b80430d6a0f7c34282092c520884039809681a3099c90480508197032406f8075013203743bd826702c213640f48051057a573a064c0df000a01d404c80dd056e17ec00f8255019213642e686850a16094c86084728193037c03a809901ba0adc2fd865904a65c5c20d90c10f65026603a82b701be18ac03e8267003e0bcc87180cb013204b412a8119023a0f7c002876f0f1e173c38a8209218e09e2060c2790be902661f483ed023a0504074407d80ea099c15b800500fa41f4064407d856e1a14b2f8a45005501d60608075019a121434f801f027609741ef8d99053e001403a80cd086a121406981b10132112c0448459064a0b8403e90c7096d02660028075019a10d43c784850c3a007c09d83df0f8604fc0818d990362117c25d88bf07d60bcc1778099098a036439a872728fa477449d84408133007c09d83df00ea04fc0d8865d034501d600f813b027e001404c80d1014a10d4a3980e10bee1e3c3c8829f1b321f0c02684bb07d60bccb8b8089003e04fc09d840f27b2187439c806107be1cac0998005020a106c06c92ad00e9041605991dd2bf6262cb29816f020a07241a440d18426012c09583de803f042c00f80d08257084c002865920f9007e085801f0a1e007c069810b019a04dc0958484826f)))) (q (q (ReplayFast.packedGroup 6 0x1e4156800504ee35140f1876f00061a9c009801505b20db4148818c8027471c05f82f2802300240118009055a001400180110026139400a836d021e02c200ac009000610ca009c76f000a0024156867d00225b24311801f0f19004600780091ce2078c00184452a0a10cc26580b8801f002410c80070006001430d825503c63514156867d00221c44b648445001e09dc19295050866001c00184b907ca52548e482c880230224004800704aa0174007876f0012001c12a82ad0cfa186cb6480791a8a078c001801108660b644cf817b03d100460078009000e0954156867d0c365b2403c800306f607a425782f3243e02343b78009000e095415682770432000c33080f3012a020c10e802905d20fd2007c009000e09546a281e3000a12ac73c4009800e000c07580070082000c1bd800500121a9c00b845508b6113412a82510756003c46f81a501460c2c0b281e9059e3fda007c255005e005417982810b1a162c6de8dc107d21e52003c00f00065cec01580330f021df4008800f000e0224001801709a2004c179845b08aa16e41bd86d7092607a42578cad201e37048008f19017605447f940138066003c22d8455000e005c009802b0f021df400885b900060a14144884d0a620f5c05d872901e500ce008800f000e02240018213014a00cc46f81e900c2013490d803d09961024081403d800a001c007856b002200ac0018213014a237c026877b0b720a7c35494d51f5e02241799069024a0cb2019c009001d00ae0078007000a00ac073878e8057001c00283bd0022003c00180052e76115422681c70bae0fbc0dd852706b9004600780070112000c1bd80050022176c359820b078a5cec2269505044648d40f44011801e001c0448003000a0f7c008878100565cec00980170d5a113410485bd0e8e121c27783d08057003c001869d2e7500461ef876f000e000c002829f04263664008868703b61652008c00f000e084c05283df000a41f4044800304ba084c104874706de076c1db400f800e0adc156867d0112003c2f096c8801f001c15b82ad1a8a078c002800f01c61df41de400f800e0adc007844503c6000ca8284330022007e2e7816c8023001c73c400f800e0adc35682ad0112000c1bd879301560af43a08279001e0824019400f800e0adc0078449055a000c1bd879305720a1c35680ab0e8201e433e8219011207a424984af00ae39e4179828907ae0d1a007c007056e1ab4156800306f61e4c0558741057a01e433e8d4503c60864044950503d210cc167837700ae173402c40078022001c044800306f607a4167800f04ce146c3be803d003e00ac13f8057037e010c0fd849d02460cc40768203062e3a02015c0070022003c0158089091e041a00fc03d000e004400782670efa007c04f800306f600ac04481e9059e267c02184b90411010e13f81f500ad00f60078011000e099c3be801f0006022400280f5007a12e421186850c6900f607a804301ea099c1bd81e9059e09fc02b821d0b9a18cc04f8d4907be474c03387fb0072070a007c01f0022001c01e800f009e1a14233400f808a001c01e85b900060dec04481e9059e007c00882310c4e1a74007827f13b602ac15e8057043a1734377805900c6012c17990e1096618d4adf842300cd012e055804a80b307a41bd84af05e6012e84987fb086e09aa007c6270972173c0a180ab0222003c1234045807a007c0088007000a012c3be8045088a173c0a180ab0d260ae40fe4045800e012c3be803d0b72000c1bd808903d20b3c00889db022e0b64342804500af37ec3b881231cb101161bd82cf008a09fc4ed86270b7207e42e695bf0cc20de2025c007007a007c008800500961e44027846700a61962025c01f0022001c43b84350b9e02ac0a1403d809600ae00f8011000e08c40448003000a1da43da802b0f22189c34e839d007a03d411183c9028500f61188627073a00f41ab8116807b58241ef401f803e00f404486272d9219ec348800300ae0164272810f25e9016601e8011011251d400f8043000d015e01e8011011251d4003800301ea010e2e78106803f00f4008808928ea352404f80050c4e5b2433c867b0d22001c001837b04fe02a4b9e81f501ea08742e686ef003e4c5c426933f0ff500f6008808900060dec13380e9007a0af4021811d0246049c74e8e9f0dce07a2021c011000e010c027c5cf0261010e021804b800e02241044043802200f404480030a2a059c08781310006088a01ec011000e0224001837b000a09fc3f885cf007a18ac23f403d8022000c044800706f609fc3f885cf02ce010c2c892f50dbe00f2021c01100060dec13f8089000e1fc42e781670b76010c1338005007a1da436f80c10b2900f6008800306f609fc0448007091e1fc2008caf50d3e037a003c00308c21ffc230808900060dec002801128ea1e3c003843480231184019907f08c200cc044800505e61afc3678011086a1e340b281e9222e01ca019c08900060dec002802b07221e340558434803f0364086400980065cea003c0ab0721000e04480650006186c01e824700ca00f400494750cfa012c3c0800303d2001c30d80050022014c027942f04f64494030801f057a09e4019898b03060ea40bc83270d76394414c8f1c80670864084401f8cfa09eca3a8255028e134c09782088013) (q (ReplayFast.packedGroup 6 0x11620982f28087102c1794041875e0bca01fc09305e500ee33082f28073156c179403587ae0bca019c09d09d500be24a80868057000c16e400f800611a4ac240018046072c2e080030b5a1dbc3bb807700560d9c2f7968b0b220624000822102ca082445880b70ce6073c45a805f0e96432400784e509d255fc36e956c8057000c145400180061dbc03b800080533b441d181d12e2202cc33a4027804a05e2011c055004a068200fc2f309b20dea00ec00305ed005600185af0b8e4d02009c4cb05e5004600181888013000c291400780a6004498b90e30462001c0048039006a161c0ef82e107660f62004c00304d9001e00f80110006001c98b825321c6156c1f18005001216fc29b82210826362c6b68d7f1a5e0dac11582450e1a20ec6c18d8511561e22004c0110006001c98b80530c5a51b412990e30ab60274118800500124c9439a8013073e0ad41ad801d002a0d44a938961034d0056002823100a6027498b90e30c5a51b4003801104a6000c00f8013073e002499282b50e6a0d6c00e826502ca156c1d180230a7a0f541fd81a70166414400a8029016e009c1ed84d505ce11742a8859b074d009e0eb925d0cfe0bb438c84b08047156c209854306e2136c1e381a6803b14fc0cd801c80274c5c029862d28da0024992801104a6001c871855b013a08c400283d70f9a4b7c2e19233018e0ecc178819b032a008c0a1801308fa02a420e402380060a944b082c0803f0044003931700a618b4a36825321c6156c04e8231000a16e400f8009264a008c1eb85c32466031c1c2819b032a1e0400940238e6a000c01182b480134c5c029862d28da001c871855b013a08c400183090a4a006c0049233073e17fc13e401f8006001c98b90e30ab6014c316946d013a08c400f8265120617542e1803e803f0014316931721c6014ca3680070022094c00182ab0a2a43b48e385b90ab607a400a96b5004e10041a18179064e27440d04015878e31743bd940c8023001c98b90e30ab6014c316946d013a08c40028003002a100c1fe801f0e6a199c330835b067a0e64132836b00560a940178543006600ec2c886890f460824237801102ca1004030834302f200f6ac181a080770014118805321c6005400f86670cc2000c98b87350c5a0cf41cc826500560a94a36802f013a0dac82883090cfe0b0c98b90e30ab60ff404e836b0a86100c029823106ca0bd4237815d0052549c099902c806700cc88c82f5066100ce170952f25f100be04e836b0c5a0e64828823100a60eca015d317003e438c00a862d0462000c3308735067a008e1ad81a6803f0054029862d28da438c11880030cc20e7c3c885ed086e014c87186670c5a4c5c11880030cc209941b5946d000e156c04e8009080d007629d83b3032a066482880c7002500560028260802303440fa9526800f001498b90e3000e0042009c26701fe050a008c55b2c35001e00381ad262e0c24029862d28da438c2ad809d0462000c00881870cce1e443c6836b079a101a008c145000f20fc8714005800a001c04a90e2800f00140238007012a49ba003c005000e02547c54007800a025400380a1000a4a6c2d681b70a1a1d4418f400d82f247f40d040078006004a002c047000a001c00680110781004e1378212801b001c00280470006127c0039477008e000c04981810a2204ec711808903d2003496d40118006024c24f400f84123e22003cf8b07fe101402380030bba51b4127800528ee001c18487811206000c2f680a1056a18bc1f1855b09e2024c2e182251e823c2427189591f1d001e04980a100060f34122800f067e41ec1d94005808e000c118862d262e438ca46946d07fe0014122800704a2003c1e6833f03320eccb89822500761e0483d400f8b72160c2c285870b7629cc100400985424c92003c09321c500168718093000a438c023862d28da523498b80070012003c3bd8903044d003e539855b078d00268718007262e09441bd800507fe156c023862d28da523423793c728725b9c053848100761dec1e396a71aea067a003c00521c60ffc023862d28da523498b823128ee1e2c3c893250b0a1da41cf800708de00243228719041100262ad82a1067d001e1f08c5d28290016871809321c6011c316946d291a4c5c04e823128ee0014003877b12061c7c02f82271f11001e39a8267155a1e3c2ad836b07ba0ecc91982b50d06107a002c55b04621e449928585073e05cc0aa92328007002400182b7000e001416f8246800b002400182b70c56002406f4003800a0294003800303550016007800700120b7c001800504261e5c12a801111be0594828877b04a207c2008c009000a16143b1400f801200143c7876f001e1acc0ad400f81ba00260098011001e19f413d80af0bea002400380050efa139c0f18474802700440078009022e39e2008c009055a139c003400f800e139c3b7800f0012000c1bd82ad1ce219f400880790026005400f96c90c4a188c03a94fd07d20bcc3ea801d03d1007e0028009043200541f28011002601e4007876f000e000c1bd801f06f607a425782f3243e025410e401f80f239c41568d4503c60b6465481e908ae12bc37582f30242475c21581d2802b004c004801100f20ab433e82190006005473c801f0d5a08241ce8356803f000c14b8283021e01a2009c0090022) (ReplayFast.packedGroup 6 0x8e00380bd000200140128021045211ac0018e2300460d0c1a0805d04da21540d08e5721be4bdc53a8269064e38ec23d8e62804711ac00d802502f2000400280210452168c0b281d106a6560c19386cd0341001e235801b004a05e40008005004208a42d18165000e0d0c00fc1d1003e0d4c711808f064d007e0008025010e00f200dc005014200043da80ad0a2a1b6c03a40078ede000400285a50ab2000c050826d055a50ac00394d5003605cc0ac8332801f000c216400b800200142d2855909e216e49f980ae800b02240f486cb0002009456e8359001612a400283a9045201ec2a5800f064e12fc1e9802d01460262007c0bd09da00042d4802520be068402e834303a2507c8d4872b1022205c4468022800b064400085610b52000c050830f000a098412c81c3048609044b28d8d24ee0bf46d28745001100160128165061e06741ac808903d2002c2548add000a07bc32883a5001e40cc7e6902504aa0c1c1258fb4801f002c012835915ba02240f4809d001e007c0b2400f8142003c000401f817a00040128179230a1cac00f85cf041a1e2c89481a10d161dbc6d983430f32221a00fc07b000215840af8a468017009400085a9011207a40b2800b0ac213f48be85d300de05e4047802f064d002e04481e9004a2b741ac8165000600042d480a102ee0ea4114800b003e1ed40bc803b00de021c0d0958306860d9c3b7826d05820b0c198808d010a00e4232403b8ca212841d28f271e46187c023401f83d2310468d83550ca212847938bcf0c7e51aa005c001004a007c047800b064d00e612082e0806f0d9c0344031a156033a016c0db097e07a425480308053331c014402ba5760002011c4190a3a0fdc21f4015808253f2006c0010b4e117c1be846280030004a8d800c80030094117800102ca152400685a1004a015482d88b9111206842358179223e1cfc1a1836701565834015400d804600941144001801a0094011830102fa0c44000834323fa0bec1b185ad018a1da402981e902ca22c445d88e92af60b1cb1b86b5185a00543c883b9281e1a2ca9f8038801b0094006822e8023000c025809300e50036012800d0686000423c83050021003602a80252a360032011c089006e43bc45b8813033a0154110859d004a00b41a183f9007e008c0f280b300760682011c5ad03d243bc45c880910fa22d42ce802502be05940458039227a008c0508799058e05e201fc03721de22dc409819d00aa088401281a115ba05a4b8880b3007716744aa80b501ca144a016c037033a01541108003011207a401d804b0d160004189802502ca097c02f834110ba216c3f9884703423b640b490ef117220242ce802512aa01dcb5c8a01016a0b4c016807d2d3900ee00080730166154402a819d004a097c0b488f3034100de012822e806b05e435d832680633e247ac8045006e084c01d803f055a010c01a80311ef635e46bd804b0f021e143be8f8720a252ac0248f032b260e4a021c045006e3ce401d80311ef60b2c30c8344807f011401b8f3900623dec165882b047900ee02280371e7200c47bd82cb047a209c41b803503d20e0c1688f6902ca00ec12b8e01296e3d1a01dc03503d200c47c080510ca200fa01ac045006e04a2018c045006e00c4109845b055900c601b8045042600d4a3b8e010c3e00dc02282cb1e720ab4018804d109220b41e184f910b623bc01d8f890f020d047c380b10c2e1ccc11a872100c900d601b804505963ce47c0860f04260ab4424862508b601341e1823b105a23bc00294311f1200e427c80451e723e04307804f0f02010c7c380350e661c8419e40519f02380417c8f7a808b000c01b8f4d008a01441558e5f023e025c04d82bf04aa3dc47a38f81062e2032028cf59000600dc7a68f8300a209547a38f8101720e1a028c0371e9a01140288e01057e3dc47a3805b010501160018f85008a0aac04a846a808b3d6400180371e9a397c04b809b04aa0944a5a8f811ed2437c1c18843297500de05b8037023e025c00182bd008900de05b87251e72397c08f8465006e3e147a388270c724432022c2a704aa011205bcf5900060aa415280bb057a3e1404a8f470c7202dc16a40bb9da6000c15282a91e723e0c8de8827106e529c7a340978ee2025a05cc6f5259502de1098f391f060dfc3098f71237a20c43ed868f0cd60aec7c240b19e9a0c6c7b14095899a22747af86f51f21014608d8094808b014438c81e88087010c00280448147027c087957680d7000c049806a80df0d54051406d8ab21694036806f0026010489982050076171c96282b4815f4144a5540ad8f6a16c403c400f8b521ed436f800e8157192c328830f03de0982054c2710851029e1e584950aa60dd2052c4fd012234aa051c01f0ba5027e0879236813b044c3f640998226087204bc14d06f502560a5837a807f00fc1bd409381aa0dea048c4d306f5023e263837a811b04cc1bd408784220dea042c0f906f5017e213805e81070a3c11640818b6e020203ec4a50ecd01ee251839480f3000c13240778a9603ba03ac00308d101ce001864c80030154000407180060e02035c0030f3501a6001864680cf000c2f7406580060d6a031c6dd11310186001821480bb000c28c4059800619ca02bc0030b91014e0018076809f000c2f6404b8006171a023c3e3077d))) (q (ReplayFast.packedGroup 4 0x3a003c0070002001400e81650096000c3bd8009001e002ca6a84510c99002e2788001000a169c2dc80070ef6007405081650012003c8e985cf0096000c326800b01ae055c187831e801f001400084b90026024413a81e90686009c4ec8438801300040028275014200740b2804b03d2169c00180250012486ca6a845f00d622fc0af841700160d0c01384390eca1cfc4a7849d0d76008411492e91222155c03685212739002e1b380668013000471180090002028400283bb000e141c025855909e2169c00185b900220174136809904ce112c2ca94f705c1002600080a102ca0014020855304ea07a432883bb0746001c395801d004a0d0c0139671014e06841938423021e070424040078002001413a801d014205940f485a7004a01c4a7e80152c7a002401383a3014e05d41934005804a0d640008005014216942ac800727e6002c00d834306ce003c033808505c1006e005846b003600940bc8001000a008411485a3003e0592005c001000a16942ac800727e6009400d817908d600842d180a102ca52ac00585250ede1db43b5883306860cf40e8835300c60c9a003c46b003600940bc8001000a00842d180a102ca16942ac84f10006001c011809900ba0d0c0e88353064e027c0cc859303ae0714029940d00f21e0415a86d90151) (q (ReplayFast.packedGroup 3 0x7440038001000a09d40f48025004e16d43b28add09da168400583a90452000c403890f0022227c4308417001a024400984b922d200d49a8400d804a001c56e82290a960ea4002804b00120d0c0e8800c8023009400380090002001456e804b0b4e1414768872b07463eac007845e8007009400380090686001456e80031026196c014400f801e0592005c165000200140528025000e00241a1827515ba1684276804b004e07a40e885a7000602842a4800f0e7e02ac21d81a125de0204b388439082e1cac018800d22be057ca9a4009806e0014003800304da01848608016800f00042ac8005003a05940038c4700b2) (ReplayFast.packedGroup 2 0x3060024015800f000a000413a802b0096000c003800b0e4e4f647d78739066e18a490d8018801700040048005005605941a180270eca012c00182db03a2001c2d380a10b72009403880571f560bac3b68153001a062c2b0843b0066068400b9573069e01fa001c0090686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35678 : (runProg 6 (evenMask 217) (s35678,get4 s35678 0) p35678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h64 h78 h84 h87 h88 h90 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,(R Z7667 u88 88),(R u1 Z3 1)⟩,⟨Z773,Z4552,Z773,Z773⟩,⟨Z1874,Z5273,Z1874,Z1874⟩,⟨(R u113 Z2519 113),(R Z6773 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3661,Z176,Z176⟩,⟨(R u30 Z1097 30),(R (R Z4830 u26 26) u90 90),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2044,(R (R Z5616 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R Z6959 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3864,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 (R Z1412 u83 83) 91),(R (R Z4984 u26 26) u90 90),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨Z2176,Z5802,Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z7181 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4178 u78 78) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1630,(R Z5143 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2317 109),(R Z6278 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3195 126),(R Z7383 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7687 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R Z826 u78 78),Z4620,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1913,(R (R Z5436 u26 26) u90 90),Z1913,Z1913⟩,⟨(R u113 Z2552 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z4871,Z1114,Z1114⟩,⟨Z2061,(R (R Z5634 u26 26) u90 90),Z2061,Z2061⟩,⟨(R u126 Z2771 126),(R Z6980 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z365,(R (R Z3997 u26 26) u90 90),Z365,Z365⟩,⟨Z1503,Z5015,Z1503,Z1503⟩,⟨(R u43 Z2223 43),(R Z5861 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,(R Z7271 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z579,(R (R Z4319 u26 26) u90 90),Z579,Z579⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2336 45),(R (R Z6400 u64 64) u83 83),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3238,(R Z7422 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7837,(R u65 Z62 65)⟩,⟨(R u84 Z921 84),(R (R Z4738 u26 26) u90 90),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1969,Z5475,Z1969,Z1969⟩,⟨(R u113 Z2603 113),Z6891,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3764,Z267,Z267⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R (R Z4908 u26 26) u78 78) u90 90),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨Z2081,Z5732,Z2081,Z2081⟩,⟨(R Z2810 u23 23),Z7031,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z397,(R (R Z4070 u26 26) u90 90),Z397,Z397⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R (R Z5060 u26 26) u78 78) u90 90),(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨(R u107 Z2240 107),(R Z6040 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),(R (R Z7306 u16 16) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z614,(R (R Z4427 u26 26) u90 90),Z614,Z614⟩,⟨Z1779,(R Z5186 u78 78),Z1779,Z1779⟩,⟨Z2435,(R Z6470 u88 88),Z2435,Z2435⟩,⟨(R u126 Z3306 126),Z7479,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u88 88),(R Z4767 u78 78),(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R u84 (R Z1040 u83 83) 84) u88 88)⟩,⟨Z1991,(R (R Z5598 u26 26) u90 90),Z1991,Z1991⟩,⟨(R u84 Z2664 84),(R Z6928 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z298 u78 78),Z3823,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1279 u26 26),Z4933,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2097,Z5769,Z2097,Z2097⟩,⟨Z2834,(R Z7111 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z460,(R (R (R Z4137 u26 26) u78 78) u90 90),Z460,Z460⟩,⟨(R u91 Z1605 91),(R (R Z5099 u78 78) u124 124),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u107 Z2275 107),Z6182,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3117 45),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4453 u26 26) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1833,(R (R Z5240 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2499 49),Z6716,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3339,Z7593,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7673 u88 88),(R u1 Z12 1)⟩,⟨Z808,Z4566,Z808,Z808⟩,⟨Z1879,Z5298,Z1879,Z1879⟩,⟨(R u49 Z2523 49),Z6786,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3672,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1101,(R (R Z4834 u26 26) u90 90),Z1101,Z1101⟩,⟨Z2049,(R (R Z5620 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2731,Z6966,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z343 87),Z3875,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z4988 u26 26) u90 90) u124 124),(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z1435 u20 20) u26 26) u27 27)⟩,⟨Z2202,Z5819,Z2202,Z2202⟩,⟨Z2871,(R (R Z7187 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4201 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1661,(R Z5150 u78 78),Z1661,Z1661⟩,⟨(R u109 Z2322 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3205 126),(R (R Z7387 u16 16) u64 64),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7767 u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4648,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1930 109),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2556 113),(R Z6862 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1131,Z4878,Z1131,Z1131⟩,⟨Z2065,(R (R Z5639 u26 26) u90 90),Z2065,Z2065⟩,⟨(R u126 Z2775 126),(R Z7000 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z375 u16 16),Z4008,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1510,Z5024,Z1510,Z1510⟩,⟨(R u107 Z2227 107),(R Z5870 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,Z7280,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),Z4337,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1754,(R Z5171 u78 78),Z1754,Z1754⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6418,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3258,(R Z7429 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z7850 u64 64),(R u65 Z66 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z4747,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨(R Z2626 u83 83),Z6902,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z273,Z3773,Z273,Z273⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R Z4913 u78 78),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨Z2085,Z5742,Z2085,Z2085⟩,⟨(R u87 Z2817 87),(R Z7036 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z403 u88 88),Z4082,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1575,(R Z5066 u78 78),Z1575,Z1575⟩,⟨(R u43 Z2245 43),Z6052,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R (R Z7319 u16 16) u64 64) u83 83),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z618,(R (R Z4431 u26 26) u90 90),Z618,Z618⟩,⟨Z1784,Z5211,Z1784,Z1784⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6478 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3318,(R (R Z7508 u83 83) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1064 u23 23),(R (R Z4800 u26 26) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2006,(R (R Z5602 u26 26) u90 90),Z2006,Z2006⟩,⟨(R Z2675 u124 124),(R Z6934 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z305,Z3829,Z305,Z305⟩,⟨Z1299,Z4957,Z1299,Z1299⟩,⟨Z2101,Z5774,Z2101,Z2101⟩,⟨Z2844,(R Z7115 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z472,(R Z4146 u78 78),Z472,Z472⟩,⟨(R u91 Z1610 91),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2301 45),(R Z6234 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7356 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z741,(R (R (R Z4458 u26 26) u90 90) u124 124),Z741,Z741⟩,⟨Z1849,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2507 113),Z6726,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,Z7619,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R (R Z7677 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z812,Z4576,Z812,Z812⟩,⟨Z1887,(R Z5304 u124 124),Z1887,Z1887⟩,⟨(R u49 Z2528 49),(R Z6800 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3680,Z185,Z185⟩,⟨Z1105,Z4851,Z1105,Z1105⟩,⟨Z2053,(R (R Z5625 u26 26) u90 90),Z2053,Z2053⟩,⟨(R Z2758 u62 62),(R Z6970 u64 64),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z348,Z3883,Z348,Z348⟩,⟨(R u84 Z1456 84),Z5005,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2206,Z5838,Z2206,Z2206⟩,⟨Z2878,(R Z7207 u83 83),Z2878,Z2878⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4216,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z5154 u78 78) u124 124),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 Z2326 109),(R Z6302 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7392 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z7816 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,Z5457,Z1950,Z1950⟩,⟨(R u49 Z2576 49),Z6870,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z4885,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2069,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2069,Z2069⟩,⟨(R u126 Z2780 126),Z7017,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z380,Z4020,Z380,Z380⟩,⟨(R Z1516 u94 94),Z5042,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2232 107),Z5978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7294 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z602,Z4344,Z602,Z602⟩,⟨Z1769,(R (R Z5175 u78 78) u124 124),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6434,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3263,(R (R Z7433 u64 64) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1029 84),(R (R (R Z4755 u26 26) u78 78) u90 90),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1982,Z5489,Z1982,Z1982⟩,⟨Z2645,Z6914,Z2645,Z2645⟩⟩,⟨⟨Z285,Z3800,Z285,Z285⟩,⟨Z1221,(R (R Z4918 u78 78) u124 124),Z1221,Z1221⟩,⟨Z2089,Z5756,Z2089,Z2089⟩,⟨Z2821,(R Z7061 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z414 1),Z4100,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5070 u78 78) u124 124),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u43 Z2249 43),Z6077,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3061,(R (R Z7331 u16 16) u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4435 u26 26) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u43 Z1801 43),Z5216,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2482,(R (R Z6492 u64 64) u88 88),Z2482,Z2482⟩,⟨Z3322,(R Z7568 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3637,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1072 87),Z4806,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2018,(R (R Z5607 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u49 Z2692 49),Z6941,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z328,Z3848,Z328,Z328⟩,⟨(R u91 Z1392 91),Z4961,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5780 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z7146,Z2852,Z2852⟩⟩,⟨⟨Z500,(R Z4156 u78 78),Z500,Z500⟩,⟨Z1614,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1614,Z1614⟩,⟨(R u45 Z2309 45),(R (R Z6246 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R Z7371 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4467 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R Z6736 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,(R Z7629 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7682 u88 88),(R u65 Z24 65)⟩,⟨Z822,Z4592,Z822,Z822⟩,⟨(R u45 Z1892 45),(R (R Z5432 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),(R Z6822 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1109 30),Z4863,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2057,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2057,Z2057⟩,⟨Z2763,(R Z6976 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z357,Z3976,Z357,Z357⟩,⟨(R u30 Z1470 30),Z5011,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2216 43),Z5853,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),(R Z7232 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4244 u124 124),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2330 45),Z6336,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z7411 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z7831 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z4708,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1964,Z5463,Z1964,Z1964⟩,⟨(R u49 Z2588 49),(R Z6877 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z258,Z3760,Z258,Z258⟩,⟨(R u87 Z1188 87),Z4897,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2077,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2077,Z2077⟩,⟨Z2792,Z7023,Z2792,Z2792⟩⟩,⟨⟨Z388,(R Z4040 u124 124),Z388,Z388⟩,⟨(R u30 Z1522 30),Z5047,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2236 107),(R Z6028 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7301 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z608,Z4365,Z608,Z608⟩,⟨Z1774,(R (R Z5180 u78 78) u124 124),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3298,Z7470,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u88 88),(R Z4761 u78 78),(R (R u84 (R Z1036 u83 83) 84) u88 88),(R (R u84 (R Z1036 u83 83) 84) u88 88)⟩,⟨Z1987,Z5498,Z1987,Z1987⟩,⟨(R Z2653 u20 20),(R (R Z6920 u16 16) u88 88),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z294 u78 78),Z3816,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1227 u20 20),Z4926,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2093,Z5762,Z2093,Z2093⟩,⟨(R u87 Z2829 87),(R (R Z7067 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1601,(R Z5093 u78 78),Z1601,Z1601⟩,⟨(R u107 Z2269 107),(R Z6106 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R (R Z7337 u16 16) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4444 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1819 107),(R (R Z5236 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2486,(R Z6688 u64 64),Z2486,Z2486⟩,⟨Z3327,(R Z7573 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3652,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1083 87),Z4812,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2025,(R (R Z5611 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2712 113),(R Z6945 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3860,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R (R Z4980 u26 26) u90 90),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨Z2155,Z5792,Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z7169 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4168 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u87 Z1618 87),(R Z5138 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2313 109),(R Z6270 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3151 109),(R (R Z7376 u16 16) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z755,Z4524,Z755,Z755⟩,⟨Z1863,Z5269,Z1863,Z1863⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,(R Z7661 u88 88),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7668 u88 88),(R u1 Z4 1)⟩,⟨Z774,Z4556,Z774,Z774⟩,⟨Z1875,Z5276,Z1875,Z1875⟩,⟨(R u113 Z2520 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3665,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1098,(R (R Z4831 u26 26) u90 90),Z1098,Z1098⟩,⟨Z2046,(R (R Z5617 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u113 Z2720 113),Z6961,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3866,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1413,(R (R Z4985 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2177,Z5807,Z2177,Z2177⟩,⟨Z2867,(R Z7182 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4180 u78 78) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1636 30),(R Z5144 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2319 109),(R Z6280 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3196 126),(R Z7384 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R Z7747 u64 64),(R u65 Z30 65)⟩,⟨(R Z827 u78 78),Z4632,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1918 109),(R (R Z5437 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1115 30),Z4872,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2062,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2062,Z2062⟩,⟨Z2772,(R (R Z6981 u64 64) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z366,(R (R Z3998 u26 26) u90 90),Z366,Z366⟩,⟨Z1506,Z5016,Z1506,Z1506⟩,⟨(R u43 Z2224 43),(R Z5863 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2898 49),Z7272,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4320 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1731,(R Z5167 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2338 45),(R Z6402 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3242,(R Z7424 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7841 u64 64),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),Z4740,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1970,Z5476,Z1970,Z1970⟩,⟨(R u113 Z2604 113),Z6895,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R Z4910 u78 78),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨Z2082,Z5738,Z2082,Z2082⟩,⟨(R Z2813 u23 23),Z7032,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4071 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u30 (R Z1544 u26 26) 30) u62 62),(R Z5063 u78 78),(R (R u30 (R Z1544 u26 26) 30) u62 62),(R (R u30 (R Z1544 u26 26) 30) u62 62)⟩,⟨(R u107 Z2241 107),Z6042,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7308 u16 16) u83 83) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z615,(R (R Z4428 u26 26) u90 90),Z615,Z615⟩,⟨Z1780,(R (R Z5187 u78 78) u124 124),Z1780,Z1780⟩,⟨(R Z2456 u64 64),(R Z6472 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3310,(R Z7485 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4771 u26 26) u90 90),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1993,(R (R Z5599 u26 26) u90 90),Z1993,Z1993⟩,⟨(R u84 Z2667 84),(R Z6929 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z299 u78 78),Z3825,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1292 91),(R Z4934 u124 124),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2098,Z5770,Z2098,Z2098⟩,⟨Z2840,(R Z7112 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z463,(R (R (R Z4138 u26 26) u78 78) u90 90),Z463,Z463⟩,⟨(R u87 Z1606 87),(R Z5101 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2277 107),(R Z6188 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3119 45),(R Z7347 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4454 u26 26) u90 90),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1837,(R (R Z5241 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2501 49),Z6718,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3341,Z7612,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3436,(R Z7674 u88 88),(R u1 Z13 1)⟩,⟨Z809,Z4567,Z809,Z809⟩,⟨Z1884,Z5299,Z1884,Z1884⟩,⟨(R u49 Z2524 49),Z6787,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3674,Z182,Z182⟩,⟨Z1102,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1102,Z1102⟩,⟨Z2050,(R (R Z5621 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2734,Z6967,Z2734,Z2734⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R u91 (R u84 Z1444 84) 91),(R (R Z4990 u26 26) u90 90),(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨Z2203,(R Z5820 u124 124),Z2203,Z2203⟩,⟨Z2872,Z7189,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4202 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1670,(R Z5151 u78 78),Z1670,Z1670⟩,⟨(R u109 Z2323 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R Z3206 u94 94) 126),(R Z7388 u16 16),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7803,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4662 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),(R (R Z5442 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z4879,Z1140,Z1140⟩,⟨Z2066,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2066,Z2066⟩,⟨Z2776,Z7010,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u16 16),Z4010,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1513 u94 94),Z5036,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2228 107),Z5903,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7282 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),Z4338,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1755,(R Z5172 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2360 109),Z6422,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,(R Z7430 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z7852 u64 64),(R u65 Z67 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4750,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1976,Z5484,Z1976,Z1976⟩,⟨Z2628,Z6904,Z2628,Z2628⟩⟩,⟨⟨Z276,Z3774,Z276,Z276⟩,⟨Z1215,(R Z4914 u78 78),Z1215,Z1215⟩,⟨Z2086,Z5753,Z2086,Z2086⟩,⟨Z2818,(R Z7041 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z404 u88 88),Z4084,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1576,(R Z5067 u78 78),Z1576,Z1576⟩,⟨(R u43 Z2246 43),(R Z6054 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7320 u16 16) u88 88),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4432 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1789 43),Z5213,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6480 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3319,(R (R (R Z7511 u64 64) u83 83) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3632,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1065 u23 23),Z4802,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2008,(R (R Z5603 u26 26) u90 90),Z2008,Z2008⟩,⟨(R u49 Z2682 49),Z6936,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R Z1305 u90 90),Z4958,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2102,Z5775,Z2102,Z2102⟩,⟨Z2846,(R Z7116 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z477,(R Z4148 u78 78),Z477,Z477⟩,⟨(R u91 Z1611 91),(R (R (R Z5119 u26 26) u78 78) u90 90),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2306 45),(R Z6236 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7358 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R (R Z5246 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2508 113),Z6727,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R Z7622 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7678 u88 88),(R u65 Z21 65)⟩,⟨Z813,(R Z4578 u124 124),Z813,Z813⟩,⟨Z1888,Z5306,Z1888,Z1888⟩,⟨(R u49 Z2529 49),(R Z6806 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3682,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1106 30),Z4859,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2054,(R (R Z5626 u26 26) u90 90),Z2054,Z2054⟩,⟨(R Z2759 u62 62),(R Z6972 u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨Z1466,Z5006,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z5843,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,(R (R Z7214 u64 64) u83 83),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z551 107),Z4224,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1676 u88 88),(R Z5157 u78 78),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 Z2327 109),(R Z6304 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7393 u16 16),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7818,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4696,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1955,Z5458,Z1955,Z1955⟩,⟨(R u49 Z2577 49),Z6871,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4886 u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2074,(R (R Z5646 u26 26) u90 90),Z2074,Z2074⟩,⟨Z2783,Z7018,Z2783,Z2783⟩⟩,⟨⟨Z381,Z4032,Z381,Z381⟩,⟨(R Z1517 u94 94),Z5043,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5982 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7295 u16 16) u88 88),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z603,Z4352,Z603,Z603⟩,⟨Z1770,(R Z5177 u78 78),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6438,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3292 126),Z7449,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1030 84),(R Z4757 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1983,(R Z5491 u124 124),Z1983,Z1983⟩,⟨(R Z2650 u20 20),(R Z6916 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z286,Z3810,Z286,Z286⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z4920 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2090,Z5757,Z2090,Z2090⟩,⟨(R u87 Z2822 87),(R Z7062 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z429,Z4104,Z429,Z429⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5072 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u43 Z2250 43),Z6086,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,(R (R Z7333 u16 16) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4436 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1807,Z5218,Z1807,Z1807⟩,⟨Z2483,(R Z6652 u64 64),Z2483,Z2483⟩,⟨Z3323,(R Z7570 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3639,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z4808,Z1076,Z1076⟩,⟨Z2020,(R (R Z5608 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u49 Z2693 49),Z6942,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3854,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1393 91),Z4962,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5783 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z7158,Z2853,Z2853⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4160 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R (R Z5123 u26 26) u78 78) u90 90),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2310 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3145 109),(R Z7372 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z751,(R (R Z4468 u26 26) u90 90),Z751,Z751⟩,⟨Z1858,Z5264,Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3378,(R Z7637 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z7683 u88 88),(R u65 Z25 65)⟩,⟨Z823,Z4600,Z823,Z823⟩,⟨(R u45 Z1898 45),(R (R Z5433 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2549 113),(R Z6823 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1110 30),Z4864,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2058,(R (R Z5631 u26 26) u90 90),Z2058,Z2058⟩,⟨Z2764,(R Z6977 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z359,(R Z3980 u78 78),Z359,Z359⟩,⟨(R u30 Z1471 30),Z5012,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2219 43),(R Z5854 u124 124),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2890 u88 88),(R Z7234 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4252,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5161 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2331 45),(R Z6346 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),Z7413,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7833,(R u1 Z43 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4720,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1965,Z5472,Z1965,Z1965⟩,⟨(R u49 Z2590 49),(R Z6885 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z3761,Z261,Z261⟩,⟨(R u87 Z1189 87),(R Z4902 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2078,Z5710,Z2078,Z2078⟩,⟨Z2795,(R Z7026 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z390,Z4048,Z390,Z390⟩,⟨(R u30 Z1527 30),(R Z5048 u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2237 107),Z6034,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,(R Z7302 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z610,Z4368,Z610,Z610⟩,⟨Z1775,(R Z5182 u78 78),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6462 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3300,Z7474,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u88 88),(R Z4763 u78 78),(R (R u84 (R Z1037 u83 83) 84) u88 88),(R (R u84 (R Z1037 u83 83) 84) u88 88)⟩,⟨Z1988,(R Z5500 u124 124),Z1988,Z1988⟩,⟨(R Z2654 u20 20),(R Z6924 u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z295 u78 78),Z3817,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,Z4927,Z1254,Z1254⟩,⟨Z2094,Z5763,Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z7090 u83 83),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4122 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1602,(R Z5094 u78 78),Z1602,Z1602⟩,⟨(R u107 Z2270 107),Z6118,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u64 64),(R (R Z7338 u16 16) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4448 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1827 107),(R (R Z5237 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2490 49),(R Z6708 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z7574 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3653,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1093,(R (R Z4827 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2032,(R (R Z5612 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2713 113),(R (R Z6947 u83 83) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,⟨(R u91 Z1409 91),(R (R Z4981 u26 26) u90 90),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2169,Z5796,Z2169,Z2169⟩,⟨(R Z2862 u64 64),(R Z7171 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4172 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1625,(R Z5140 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2314 109),(R Z6272 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 Z3185 126),(R Z7377 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z758,Z4532,Z758,Z758⟩,⟨Z1864,Z5270,Z1864,Z1864⟩,⟨(R u113 Z2516 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z7662 u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3432,(R Z7669 u88 88),(R u1 Z6 1)⟩,⟨Z775,Z4560,Z775,Z775⟩,⟨Z1876,Z5293,Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z6780,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3670,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1099,(R (R Z4832 u26 26) u90 90),Z1099,Z1099⟩,⟨Z2047,(R (R Z5618 u26 26) u90 90),Z2047,Z2047⟩,⟨(R u113 Z2725 113),Z6963,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨Z1432,(R (R Z4986 u26 26) u90 90),Z1432,Z1432⟩,⟨Z2178,(R Z5808 u124 124),Z2178,Z2178⟩,⟨Z2868,(R Z7183 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z521 43),(R Z4188 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5145 u78 78) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),(R Z6284 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3198 126),(R Z7385 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,Z7748,(R u65 Z31 65)⟩,⟨Z828,Z4636,Z828,Z828⟩,⟨(R u109 Z1924 109),(R (R Z5438 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2554 113),Z6842,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R Z4873 u124 124),Z1127,Z1127⟩,⟨Z2063,(R (R Z5637 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2773,Z6995,Z2773,Z2773⟩⟩,⟨⟨Z369,(R (R Z3999 u26 26) u90 90),Z369,Z369⟩,⟨Z1507,Z5017,Z1507,Z1507⟩,⟨(R u43 Z2225 43),Z5865,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z7277 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4325,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1742,(R Z5168 u78 78),Z1742,Z1742⟩,⟨(R u109 Z2356 109),(R Z6404 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3244,(R Z7427 u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7843,(R u65 Z64 65)⟩,⟨(R u84 Z925 84),Z4742,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1972,Z5477,Z1972,Z1972⟩,⟨(R u113 Z2612 113),(R Z6900 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z271,Z3769,Z271,Z271⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R Z4911 u78 78),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨Z2815,(R Z7033 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z401,(R (R Z4072 u26 26) u90 90),Z401,Z401⟩,⟨(R (R u30 (R Z1545 u26 26) 30) u62 62),(R Z5064 u78 78),(R (R u30 (R Z1545 u26 26) 30) u62 62),(R (R u30 (R Z1545 u26 26) 30) u62 62)⟩,⟨(R u43 Z2243 43),Z6044,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7312 u16 16) u83 83),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z616,(R (R Z4429 u26 26) u90 90),Z616,Z616⟩,⟨Z1781,(R (R Z5191 u78 78) u124 124),Z1781,Z1781⟩,⟨(R Z2457 u16 16),(R Z6474 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3315 u124 124),(R (R Z7506 u83 83) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z4773,Z1042,Z1042⟩,⟨Z1994,(R (R Z5600 u26 26) u90 90),Z1994,Z1994⟩,⟨(R u84 Z2670 84),(R (R Z6931 u16 16) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R u91 Z1293 91),(R (R Z4953 u26 26) u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2099,(R Z5771 u124 124),Z2099,Z2099⟩,⟨Z2841,(R Z7113 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z466,(R (R (R Z4139 u26 26) u78 78) u90 90),Z466,Z466⟩,⟨Z1608,(R (R (R Z5116 u26 26) u78 78) u90 90),Z1608,Z1608⟩,⟨(R u45 Z2299 45),(R Z6230 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),(R (R Z7352 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4455 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1841,(R (R Z5242 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u49 Z2505 49),(R Z6719 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R Z7617 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R Z7675 u88 88),(R u1 Z18 1)⟩,⟨Z810,Z4568,Z810,Z810⟩,⟨Z1885,(R Z5300 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2525 49),Z6788,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3675,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u30 Z1103 30),(R (R Z4837 u26 26) u90 90),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2051,(R (R (R Z5622 u26 26) u90 90) u124 124),Z2051,Z2051⟩,⟨Z2750,Z6968,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z345 87),Z3881,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1445 91),Z5003,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨Z2874,(R Z7190 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4203 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5152 u78 78),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 Z2324 109),Z6298,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7389 u16 16),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7805,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z5455,Z1939,Z1939⟩,⟨(R u113 Z2558 113),Z6865,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4880 u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2067,(R (R Z5642 u26 26) u90 90),Z2067,Z2067⟩,⟨(R u126 Z2777 126),(R Z7015 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4012,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1514 u94 94),Z5038,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5966 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,(R Z7286 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z592,Z4340,Z592,Z592⟩,⟨Z1756,(R Z5173 u78 78),Z1756,Z1756⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6426,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3261,(R Z7431 u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4751 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1979,(R Z5485 u124 124),Z1979,Z1979⟩,⟨Z2633,(R Z6905 u88 88),Z2633,Z2633⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨Z1216,(R Z4915 u78 78),Z1216,Z1216⟩,⟨Z2087,Z5754,Z2087,Z2087⟩,⟨Z2819,(R (R Z7056 u16 16) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R Z405 u88 88),Z4088,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1582,(R Z5068 u78 78),Z1582,Z1582⟩,⟨(R u43 Z2247 43),(R Z6056 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3054,(R Z7326 u16 16),Z3054,Z3054⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4433 u26 26) u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1792 43),Z5214,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2480,(R Z6488 u88 88),Z2480,Z2480⟩,⟨Z3320,(R Z7546 u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u87 Z1070 87),Z4804,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2015,(R (R Z5604 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u49 Z2686 49),Z6939,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨(R u91 Z1387 91),Z4959,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5778,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R Z7117 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z483 u26 26),(R Z4152 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u87 Z1612 87),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2307 45),(R (R Z6240 u16 16) u83 83),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7361 u16 16) u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4465 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,Z5258,Z1853,Z1853⟩,⟨(R u113 Z2509 113),(R Z6730 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7679 u88 88),(R u65 Z22 65)⟩,⟨Z820,(R Z4580 u124 124),Z820,Z820⟩,⟨Z1889,(R Z5307 u124 124),Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z6811,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3683,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1107,Z4860,Z1107,Z1107⟩,⟨Z2055,(R (R Z5627 u26 26) u90 90),Z2055,Z2055⟩,⟨(R Z2760 u62 62),(R Z6974 u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨(R u30 Z1467 30),Z5007,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2213 43),(R Z5844 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,(R Z7215 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4232,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5158 u78 78),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2328 109),Z6328,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R (R Z7394 u16 16) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7822 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4698 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1956,Z5460,Z1956,Z1956⟩,⟨(R u49 Z2578 49),Z6872,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z249,Z3758,Z249,Z249⟩,⟨(R Z1146 u94 94),Z4894,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2075,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2075,Z2075⟩,⟨Z2787,(R Z7021 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z383,Z4036,Z383,Z383⟩,⟨Z1518,(R Z5044 u124 124),Z1518,Z1518⟩,⟨(R u107 Z2234 107),Z6005,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2978 126),(R Z7299 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z604,Z4356,Z604,Z604⟩,⟨Z1771,(R Z5178 u78 78),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6442,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 Z3293 126),Z7468,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z87,Z3598,Z87,Z87⟩,⟨(R u84 Z1031 84),(R Z4759 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1985,Z5494,Z1985,Z1985⟩,⟨(R Z2651 u20 20),(R Z6917 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,⟨(R (R Z1223 u20 20) u23 23),Z4922,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2091,(R Z5758 u124 124),Z2091,Z2091⟩,⟨(R u87 Z2823 87),(R Z7063 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1599 91),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u43 Z2251 43),Z6096,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3073 u64 64),(R (R Z7335 u16 16) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4440 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1815 107),(R Z5219 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2484,(R Z6672 u64 64),Z2484,Z2484⟩,⟨Z3325,(R Z7571 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3641,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1077,Z4809,Z1077,Z1077⟩,⟨Z2021,(R (R Z5609 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z6943,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨(R u91 Z1399 91),(R Z4963 u124 124),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5789,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z7162 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z507 u78 78),(R Z4162 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R (R (R Z5124 u26 26) u78 78) u90 90) u124 124),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2311 45),(R Z6256 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3147 109),(R Z7373 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z752,Z4516,Z752,Z752⟩,⟨Z1859,Z5267,Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R Z6747 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R Z7648 u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R (R Z7684 u64 64) u88 88),(R u65 Z27 65)⟩,⟨(R Z824 u78 78),Z4604,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u45 Z1899 45),(R (R Z5434 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2550 113),(R Z6824 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3694,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 Z1112 30),Z4868,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2059,(R (R Z5632 u26 26) u90 90),Z2059,Z2059⟩,⟨(R u126 Z2768 126),(R Z6978 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z360,Z3989,Z360,Z360⟩,⟨(R u30 Z1475 30),Z5013,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2221 43),Z5856,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2891 u88 88),(R Z7235 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z565,(R (R Z4317 u26 26) u90 90),Z565,Z565⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5162 u78 78) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2333 45),(R Z6348 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3236 u64 64),Z7417,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7834,(R u1 Z44 1)⟩,⟨(R Z906 u20 20),(R Z4728 u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1966,Z5473,Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6888,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z3762,Z262,Z262⟩,⟨(R u87 Z1190 87),(R Z4904 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2079,(R Z5714 u124 124),Z2079,Z2079⟩,⟨Z2801,Z7027,Z2801,Z2801⟩⟩,⟨⟨Z392,(R Z4052 u78 78),Z392,Z392⟩,⟨(R u30 Z1533 30),Z5050,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2238 107),Z6036,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3002 43),(R Z7303 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z612,(R (R Z4425 u26 26) u90 90),Z612,Z612⟩,⟨Z1777,(R Z5183 u78 78),Z1777,Z1777⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6466 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3304 126),Z7475,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),(R Z4764 u78 78),(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨Z1989,Z5502,Z1989,Z1989⟩,⟨Z2660,(R Z6925 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨(R (R Z1275 u26 26) u27 27),Z4931,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2095,Z5764,Z2095,Z2095⟩,⟨(R u87 Z2832 87),(R (R Z7094 u64 64) u83 83),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z455,(R Z4124 u78 78),Z455,Z455⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5096 u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u107 Z2272 107),(R Z6168 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3078 u64 64),(R (R Z7339 u16 16) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4450 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1828 107),(R (R Z5238 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,(R Z7576 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z174,Z3654,Z174,Z174⟩,⟨Z1095,(R (R Z4828 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2038,(R (R Z5613 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2714 113),(R Z6955 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3862,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R Z1410 u83 83) 91),(R (R Z4982 u26 26) u90 90),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨Z2173,Z5797,Z2173,Z2173⟩,⟨(R Z2864 u64 64),(R Z7173 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4174 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u30 Z1626 30),(R Z5141 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2315 109),(R Z6274 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 Z3186 126),(R Z7378 u16 16),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z761,Z4536,Z761,Z761⟩,⟨Z1866,Z5271,Z1866,Z1866⟩,⟨(R u113 Z2517 113),(R Z6771 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,(R Z7664 u88 88),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R (R Z7672 u64 64) u88 88),(R u1 Z8 1)⟩,⟨Z776,Z4565,Z776,Z776⟩,⟨Z1877,(R Z5295 u124 124),Z1877,Z1877⟩,⟨Z2522,(R Z6781 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z180,Z3671,Z180,Z180⟩,⟨(R u30 Z1100 30),(R (R Z4833 u26 26) u90 90),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2048,(R (R Z5619 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u113 Z2726 113),Z6964,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3870,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R Z4987 u26 26) u90 90),(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨Z2201,Z5818,Z2201,Z2201⟩,⟨Z2869,(R Z7185 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z525 43),Z4193,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1658,(R Z5149 u78 78),Z1658,Z1658⟩,⟨(R u109 Z2321 109),(R Z6286 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3201 126),(R Z7386 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7762 u64 64),(R u65 Z32 65)⟩,⟨(R Z829 u78 78),(R Z4640 u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1925 109),(R (R Z5439 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z4876,Z1128,Z1128⟩,⟨Z2064,(R (R Z5638 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u126 Z2774 126),Z6997,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z372,(R (R Z4000 u26 26) u90 90),Z372,Z372⟩,⟨Z1509,Z5020,Z1509,Z1509⟩,⟨(R u107 Z2226 107),(R Z5867 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7278,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4333,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1743,(R (R Z5169 u78 78) u124 124),Z1743,Z1743⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3246,(R Z7428 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,(R Z7847 u64 64),(R u65 Z65 65)⟩,⟨(R Z934 u90 90),Z4744,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1973,(R Z5478 u124 124),Z1973,Z1973⟩,⟨(R u113 Z2613 113),(R Z6901 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z272,Z3771,Z272,Z272⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4912 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2084,(R Z5740 u124 124),Z2084,Z2084⟩,⟨Z2816,(R Z7035 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R Z402 u88 88),Z4080,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1572,(R Z5065 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z6050,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R (R Z7314 u16 16) u83 83),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z617,(R (R Z4430 u26 26) u90 90),Z617,Z617⟩,⟨Z1782,(R (R Z5209 u26 26) u90 90),Z1782,Z1782⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6476 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3317,(R (R Z7507 u83 83) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1063 u23 23),(R Z4781 u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1995,(R (R Z5601 u26 26) u90 90),Z1995,Z1995⟩,⟨(R u84 Z2673 84),Z6933,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z302,Z3828,Z302,Z302⟩,⟨(R u91 Z1296 91),Z4955,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2100,Z5773,Z2100,Z2100⟩,⟨Z2843,(R Z7114 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z470,(R (R (R Z4140 u26 26) u78 78) u90 90),Z470,Z470⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2300 45),(R Z6232 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3127 u62 62),(R Z7354 u16 16),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨Z724,(R (R Z4456 u26 26) u90 90),Z724,Z724⟩,⟨Z1847,(R (R Z5243 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R Z7676 u88 88),(R u65 Z19 65)⟩,⟨Z811,Z4572,Z811,Z811⟩,⟨Z1886,Z5303,Z1886,Z1886⟩,⟨(R u49 Z2526 49),Z6789,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3677,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1104 30),Z4849,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2052,(R (R Z5624 u26 26) u90 90),Z2052,Z2052⟩,⟨(R Z2756 u62 62),Z6969,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z346 87),Z3882,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5004,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨Z2205,(R Z5829 u124 124),Z2205,Z2205⟩,⟨Z2877,Z7198,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4204 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z5153 u78 78),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2325 109),Z6300,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R (R Z7391 u16 16) u64 64),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R Z7811 u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4680,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,Z5456,Z1943,Z1943⟩,⟨Z2575,Z6869,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4884,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2068,(R (R Z5643 u26 26) u90 90),Z2068,Z2068⟩,⟨(R u126 Z2778 126),Z7016,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4016,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1515 u94 94),Z5041,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2230 107),(R Z5968 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R Z7291 u64 64),Z2960,Z2960⟩⟩,⟨⟨Z597,Z4341,Z597,Z597⟩,⟨Z1768,(R Z5174 u78 78),Z1768,Z1768⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6430,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3262,(R Z7432 u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4753 u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1981,Z5487,Z1981,Z1981⟩,⟨Z2642,Z6913,Z2642,Z2642⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨Z1217,(R Z4917 u78 78),Z1217,Z1217⟩,⟨Z2088,Z5755,Z2088,Z2088⟩,⟨(R u87 Z2820 87),(R Z7060 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,⟨Z1588,(R Z5069 u78 78),Z1588,Z1588⟩,⟨(R u43 Z2248 43),Z6076,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3056,(R Z7328 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4434 u26 26) u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u43 Z1793 43),Z5215,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2481,(R (R Z6490 u64 64) u88 88),Z2481,Z2481⟩,⟨Z3321,(R (R Z7560 u64 64) u83 83),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,⟨(R u87 Z1071 87),Z4805,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2017,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2017,Z2017⟩,⟨(R u49 Z2688 49),Z6940,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z318,Z3847,Z318,Z318⟩,⟨(R u91 Z1390 91),Z4960,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5779,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,Z7131,Z2850,Z2850⟩⟩,⟨⟨Z489,(R Z4153 u78 78),Z489,Z489⟩,⟨(R u87 Z1613 87),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2308 45),(R Z6242 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7370 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4466 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1854,Z5259,Z1854,Z1854⟩,⟨(R u113 Z2510 113),(R Z6732 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,Z7628,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R (R Z7681 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z821,Z4588,Z821,Z821⟩,⟨Z1890,(R Z5311 u124 124),Z1890,Z1890⟩,⟨(R u49 Z2531 49),Z6812,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3684,Z189,Z189⟩,⟨Z1108,Z4861,Z1108,Z1108⟩,⟨Z2056,(R (R Z5628 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u126 Z2762 126),(R Z6975 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z356,Z3886,Z356,Z356⟩,⟨(R u30 Z1468 30),Z5008,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2214 43),Z5846,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u88 88),(R Z7228 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R (R Z7396 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7826 u64 64),(R u1 Z41 1)⟩,⟨Z883,(R Z4700 u124 124),Z883,Z883⟩,⟨Z1962,(R Z5461 u124 124),Z1962,Z1962⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3759,Z256,Z256⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4895 u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2076,(R (R Z5649 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2789,Z7022,Z2789,Z2789⟩⟩,⟨⟨Z384,(R Z4038 u124 124),Z384,Z384⟩,⟨(R u30 Z1521 30),Z5046,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2235 107),Z6007,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2989 126),(R Z7300 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z605,(R Z4360 u124 124),Z605,Z605⟩,⟨Z1772,(R Z5179 u78 78),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3294 126),Z7469,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z88,Z3599,Z88,Z88⟩,⟨(R u84 Z1035 84),(R Z4760 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1986,(R Z5496 u124 124),Z1986,Z1986⟩,⟨(R Z2652 u20 20),(R Z6919 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z292,Z3813,Z292,Z292⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z4924 u26 26) u90 90),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2092,Z5761,Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R Z7065 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1600 87),(R Z5091 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 Z2252 43),(R Z6100 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3074 u64 64),(R (R Z7336 u16 16) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4442 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1818 107),Z5221,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2485,Z6677,Z2485,Z2485⟩,⟨Z3326,(R Z7572 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3645,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z1082 87),(R Z4810 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2022,(R (R Z5610 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u113 Z2708 113),Z6944,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨(R u91 (R Z1407 u83 83) 91),Z4965,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5791,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,(R Z7166 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4166 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 Z1617 91),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2312 45),(R Z6266 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),(R Z7374 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z753,Z4520,Z753,Z753⟩,⟨Z1862,Z5268,Z1862,Z1862⟩,⟨(R u113 Z2514 113),Z6758,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,(R (R Z7651 u64 64) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R Z7686 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R Z825 u78 78),Z4608,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u45 Z1905 45),(R (R Z5435 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2551 113),(R Z6825 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1113 30),Z4869,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2060,(R (R Z5633 u26 26) u90 90),Z2060,Z2060⟩,⟨(R u126 Z2769 126),(R Z6979 u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z363,Z3992,Z363,Z363⟩,⟨Z1492,Z5014,Z1492,Z1492⟩,⟨(R u43 Z2222 43),(R Z5857 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u88 88),(R (R Z7237 u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z573,(R (R Z4318 u26 26) u90 90),Z573,Z573⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5165 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6350 u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7419,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R Z7836 u64 64),(R u1 Z45 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z4736,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1967,Z5474,Z1967,Z1967⟩,⟨(R u113 Z2602 113),(R Z6889 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z3763,Z263,Z263⟩,⟨(R u87 Z1194 87),(R Z4906 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2080,Z5719,Z2080,Z2080⟩,⟨Z2804,(R Z7030 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z394,(R (R Z4069 u26 26) u90 90),Z394,Z394⟩,⟨(R u30 (R Z1540 u26 26) 30),(R Z5058 u78 78),(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u107 Z2239 107),(R Z6038 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3005 43),(R Z7305 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z613,(R (R Z4426 u26 26) u90 90),Z613,Z613⟩,⟨Z1778,(R (R Z5184 u78 78) u124 124),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6468 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3305 126),(R Z7478 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3609,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R (R Z4765 u78 78) u124 124),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1990,Z5505,Z1990,Z1990⟩,⟨(R u84 Z2661 84),(R Z6926 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z297 u78 78),Z3822,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1276 u26 26) u27 27),Z4932,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2096,Z5768,Z2096,Z2096⟩,⟨(R u87 Z2833 87),(R Z7095 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,(R Z4132 u78 78),Z459,Z459⟩,⟨(R u91 Z1604 91),(R Z5098 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u107 Z2273 107),(R Z6170 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,(R (R Z7340 u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4452 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1830 107),(R (R Z5239 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2495 49),(R Z6715 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3337,(R (R Z7577 u64 64) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3656,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1096,(R (R Z4829 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2043,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2043,Z2043⟩,⟨(R u113 Z2718 113),(R (R Z6958 u64 64) u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z3863,Z335,Z335⟩,⟨(R u91 (R Z1411 u83 83) 91),(R (R Z4983 u26 26) u90 90),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨Z2175,Z5798,Z2175,Z2175⟩,⟨(R Z2865 u64 64),(R (R Z7176 u16 16) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z512,(R Z4176 u78 78),Z512,Z512⟩,⟨(R u30 Z1627 30),(R Z5142 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2316 109),(R Z6276 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u126 Z3189 126),(R (R Z7382 u16 16) u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z772,Z4540,Z772,Z772⟩,⟨Z1867,Z5272,Z1867,Z1867⟩,⟨(R u113 Z2518 113),(R Z6772 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3401,(R (R Z7666 u64 64) u88 88),Z3401,Z3401⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35678 ok35678)
