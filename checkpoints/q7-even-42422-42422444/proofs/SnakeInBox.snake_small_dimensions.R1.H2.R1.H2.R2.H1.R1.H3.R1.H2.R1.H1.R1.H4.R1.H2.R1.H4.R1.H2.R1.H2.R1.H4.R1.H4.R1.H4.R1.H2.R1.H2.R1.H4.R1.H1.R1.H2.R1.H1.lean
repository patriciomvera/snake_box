import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s40233 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3219847) (lf 909808495569223700) (lf 1597579)) (node (lf 1053944578930204810) (lf 837748703984304144) (lf 1108015258624950376) (lf 1053944578930204810)) (node (lf 5302198343) (lf 9150666024534118629430) (lf 5302198343) (lf 5302198343)) (node (lf 6376087639) (lf 1157560355573907498) (lf 6376087639) (lf 6376087639))) (node (node (lf 113811198713999) (lf 3424567) (lf 9076563787469136674854) (lf 113811198713999)) (node (lf 11879702673) (lf 900805695837372444) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 9298276018015710412876) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047028777) (lf 1157554860700041298) (lf 7047028777) (lf 7047028777))) (node (node (lf 84628054252200188107194376) (lf 3277173) (lf 9224254835848416624682) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 8855274917277769089064) (lf 3825655833) (lf 3825655833)) (node (lf 1522266157846528083) (lf 1157509776025010188) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107217) (lf 7748398199865981878284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613844549646) (lf 927853686511222860) (lf 9002902928456405270596) (lf 10551960982613844549646)) (node (lf 16980091061) (lf 810743598894448686) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 1157562553120800788) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943288) (lf 7748515294555805351950) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 109962438246537) (lf 3293453) (lf 9224119719063502241818) (lf 109962438246537)) (node (lf 130303739125901) (lf 1116971880881782800) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 8855364999165921312826) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 1157559256599134258) (lf 778329) (lf 778329))) (node (node (lf 26939175837705) (lf 3342661) (lf 8781532975879558823974) (lf 26939175837705)) (node (lf 133603213631667) (lf 1134992876461064220) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028197556239) (lf 1117009264277127252) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1157555961956515948) (lf 1941613) (lf 1941613))) (node (node (lf 50031738740763) (lf 3441021) (lf 1125993373519118378) (lf 50031738740763)) (node (lf 16711622809) (lf 9150666016837537234984) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400518164) (lf 1071945231396356108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 891789699013197836) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319065) (lf 131954482593904) (lf 9076870048736472842308) (lf 1319065)) (node (lf 12819325111) (lf 900815591442022446) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 141297579786266) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067229371) (lf 1098956382189453326) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 42334217707533) (lf 3375389) (lf 882790196339834906) (lf 42334217707533)) (node (lf 97318524510351) (lf 9298140881439586730008) (lf 97318524510351) (lf 97318524510351)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 1157560357318737988) (lf 1777873) (lf 1777873))) (node (node (lf 221205) (lf 3490125) (lf 945847188192903206) (lf 221205)) (node (lf 12148170901) (lf 8855274911780210950174) (lf 12148170901) (lf 12148170901)) (node (lf 131405532684431) (lf 88520082333708) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 7231925392399170682888) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286173) (lf 927848735823216664) (lf 8707755013380910923826) (lf 1286173)) (node (lf 105015911276715) (lf 8855274919476792344620) (lf 105015911276715) (lf 105015911276715)) (node (lf 8117540287063797563540) (lf 891801246435426318) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205941) (lf 6567707501054132387854) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100067236446375) (lf 6346391609265000529936) (lf 1071965570348154950) (lf 100067236446375)) (node (lf 1564849) (lf 9298140893534214635566) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 891803996489564198) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727329366077) (lf 7231871355800711905300) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 918828892453707914) (lf 3162411) (lf 9076743924857162055706) (lf 918828892453707914)) (node (lf 8781442908838841073806) (lf 7527046286976412385308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 1117002667207360584) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 1157560357452955718) (lf 16443547845) (lf 16443547845))) (node (node (lf 98966516727957) (lf 3473761) (lf 9076897053841562697766) (lf 98966516727957)) (node (lf 12416639155) (lf 9150566932148176764958) (lf 12416639155) (lf 12416639155)) (node (lf 5436416017) (lf 891801246032773128) (lf 5436416017) (lf 5436416017)) (node (lf 8523735119) (lf 1071931485487693832) (lf 8523735119) (lf 8523735119))) (node (node (lf 103914386137229) (lf 954870334929666092) (lf 9224317890641246437426) (lf 103914386137229)) (node (lf 1548349) (lf 8043744281021662281772) (lf 1548349) (lf 1548349)) (node (lf 14967038163) (lf 747686058761961492) (lf 14967038163) (lf 14967038163)) (node (lf 66528440148023) (lf 8781397854696597929998) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 828759099802173576) (lf 774698309201002512) (lf 1098989367538286666) (lf 828759099802173576)) (node (lf 1663171) (lf 981883683269722164) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 1157562554328760358) (lf 8389369941) (lf 8389369941)) (node (lf 69827243728959) (lf 7453286327881157722132) (lf 69827243728959) (lf 69827243728959))))) (node (node (node (node (lf 40133852274697) (lf 3449251) (lf 1071938082557460500) (lf 40133852274697)) (node (lf 59926403964941) (lf 7600977371862391160848) (lf 1108019656671527016) (lf 59926403964941)) (node (lf 117661167575234) (lf 1135007170112225334) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604055) (lf 891810593559330866) (lf 8523604055) (lf 8523604055))) (node (node (lf 113811198828687) (lf 3375425) (lf 7453286337776762372134) (lf 113811198828687)) (node (lf 16174686381) (lf 9298077833243826683932) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 981897976920883278) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500509225) (lf 1157559258746617938) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14563877001) (lf 3424633) (lf 8707755008982864412714) (lf 14563877001)) (node (lf 3825541145) (lf 7527172394363048755240) (lf 3825541145) (lf 3825541145)) (node (lf 133605361377491) (lf 801729253753634828) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107209818288) (lf 7453286323483111211020) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014032031887) (lf 954876383787122766) (lf 909834883848290372) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 7896026214343152943150) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885015) (lf 1157518573057687578) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284664) (lf 891790798524825614) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11476770955) (lf 3375377) (lf 765696606027989018) (lf 11476770955)) (node (lf 15906349229) (lf 8043492068447412797464) (lf 15906349229) (lf 15906349229)) (node (lf 119310502125705) (lf 8855419042361449857082) (lf 119310502125705) (lf 119310502125705)) (node (lf 729169) (lf 891820489163980868) (lf 729169) (lf 729169))) (node (node (lf 82209907429036952849055752) (lf 3408201) (lf 7748524314949199642662) (lf 82209907429036952849055752)) (node (lf 133053390684339) (lf 7600833264370896437278) (lf 133053390684339) (lf 133053390684339)) (node (lf 100949364644900102929432590) (lf 1117010363788755030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1157559260625666158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 120407194837147) (lf 3359103) (lf 9224480015829785559082) (lf 120407194837147)) (node (lf 67624193450027) (lf 1116985075021316136) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510330785941) (lf 1157560353560641548) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867061) (lf 7748542315054057996300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15369412777) (lf 6862873421732043227152) (lf 8707773038774536716358) (lf 15369412777)) (node (lf 12819292319) (lf 7822347324439237607470) (lf 12819292319) (lf 12819292319)) (node (lf 104575551798932480008470554) (lf 1157555956453589018) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1135045111048913114) (lf 9076897040647423164430) (lf 1135045111048913114) (lf 1135045111048913114)))) (node (node (node (lf 95117487743115) (lf 3490077) (lf 7748524308352129875994) (lf 95117487743115)) (node (lf 105015105904807) (lf 9298275989428408090648) (lf 105015105904807) (lf 105015105904807)) (node (lf 120410282221707) (lf 927851482857455688) (lf 120410282221707) (lf 120410282221707)) (node (lf 1712289) (lf 945864784204152902) (lf 1712289) (lf 1712289))) (node (node (lf 679963) (lf 3277139) (lf 9076743931454231822374) (lf 679963)) (node (lf 16443187381) (lf 7600959365160463040542) (lf 16443187381) (lf 16443187381)) (node (lf 8781587041621250719886) (lf 141303216980001) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9298240007368016167084) (lf 801715507442368520) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 33537051025421) (lf 900827138327379996) (lf 9224263847445717893170) (lf 33537051025421)) (node (lf 138001528610987) (lf 7600977387255553949740) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002018649834291348) (lf 945844441963970574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 9002677718788222386190) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1384489) (lf 7600770206279531741200) (lf 8781713137456840015942) (lf 1384489)) (node (lf 1548465) (lf 1080959576537169966) (lf 1548465) (lf 1548465)) (node (lf 138003407855771) (lf 945847192018108454) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 8707610881700160389140) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 43432789811215) (lf 3309867) (lf 1098962979259219994) (lf 43432789811215)) (node (lf 3288719405) (lf 6862972507520915324956) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 9298086866831360507980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974953) (lf 1062960573539254346) (lf 974953) (lf 974953))) (node (node (lf 12282224793) (lf 3244397) (lf 7453286339975785627690) (lf 12282224793)) (node (lf 105015642841255) (lf 9298239963929923944478) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948559) (lf 1062938031873163272) (lf 16174948559) (lf 16174948559)) (node (lf 131407411798191) (lf 6567707499954620760076) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 8117288054694580748428) (lf 981891932828155950) (lf 1107983372787712050) (lf 8117288054694580748428)) (node (lf 8389107771) (lf 8855419034664868462636) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068487) (lf 891801246838079508) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538359) (lf 7231889366900686536718) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 163830319906859) (lf 8043564121643404345360) (lf 9076870052035007725642) (lf 163830319906859)) (node (lf 1459212463857270853) (lf 1116991672091082804) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369885) (lf 1157532867782803498) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 8781451901190661357588) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1188989886728896521) (lf 3383707) (lf 7231871359099246788634) (lf 1188989886728896521)) (node (lf 11068532865974057410572) (lf 8043708236831480463376) (lf 9224480056511715786868) (lf 11068532865974057410572)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523603999) (lf 945853789087875122) (lf 8523603999) (lf 8523603999))) (node (node (lf 927837191354318991) (lf 3506497) (lf 8781451911086266007590) (lf 927837191354318991)) (node (lf 1466419) (lf 9298113862040845713436) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1117005965742243918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 141303082745960) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080612379) (lf 3187075) (lf 7748542331546732412970) (lf 2080612379)) (node (lf 12416639145) (lf 9298077839840896450600) (lf 12416639145) (lf 12416639145)) (node (lf 1089990970954113218) (lf 891801246301208588) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 8781451896792614846476) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140627843104910) (lf 113262784921678) (lf 9076743947946906239044) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 7600896323561772761134) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1157532866709061658) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 7748542316153569624078) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13624270987) (lf 3490065) (lf 7748434236359582302234) (lf 13624270987)) (node (lf 26941189349415) (lf 819738703521300504) (lf 26941189349415) (lf 26941189349415)) (node (lf 972888033719779464) (lf 9150666026733141884986) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1827033) (lf 1157540566109143108) (lf 1827033) (lf 1827033))) (node (node (lf 97316510998665) (lf 3539273) (lf 9002902911963730853926) (lf 97316510998665)) (node (lf 64324987412501) (lf 7379481342685233922078) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858267791) (lf 1080983765792981082) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 1157562559563251828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 102815008776331) (lf 3473791) (lf 882803390479368242) (lf 102815008776331)) (node (lf 67623924883483) (lf 8855220876281263800364) (lf 67623924883483) (lf 67623924883483)) (node (lf 134704738771141) (lf 1157506477624295438) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675405039931916340) (lf 8781596011980690964492) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 15302230184) (lf 6346382602065745772560) (lf 9224281872839343685702) (lf 15302230184)) (node (lf 516153) (lf 9298086850338686091310) (lf 516153) (lf 516153)) (node (lf 138003542139091) (lf 1157560354500165658) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 7231817312605183361044) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 112711552835723) (lf 3440927) (lf 9224263834251578359834) (lf 112711552835723)) (node (lf 131404458746027) (lf 6420178592157042720796) (lf 131404458746027) (lf 131404458746027)) (node (lf 129206509461643) (lf 9298113886230101524552) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876163) (lf 108860309045318) (lf 1876163) (lf 1876163))) (node (node (lf 5704491029) (lf 3473749) (lf 1098969576328986662) (lf 5704491029)) (node (lf 16443154581) (lf 8855355976573503766558) (lf 16443154581) (lf 16443154581)) (node (lf 1712209) (lf 725157614459142152) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 7748515291257270468616) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85837127663781805736280076) (lf 107212853723164) (lf 8781560004074392862770) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 8855355984270085161004) (lf 138001260109979) (lf 138001260109979)) (node (lf 65426781003847) (lf 1157554856136638478) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150688575524852891828) (lf 693632414920163342) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10920940896786848227336) (lf 6641602564839673528336) (lf 9224480031222948347974) (lf 10920940896786848227336)) (node (lf 1515681) (lf 7527091336166825705524) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675162) (lf 1062940782329954342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 6567806583544469602324) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1216014782356914191) (lf 3457325) (lf 9076870025646728658970) (lf 1216014782356914191)) (node (lf 3288703017) (lf 8855220867485170778140) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (node (lf 909383) (lf 1098989370558283850) (lf 909383) (lf 909383))) (node (node (lf 12215107736) (lf 3375473) (lf 9002812842170206535722) (lf 12215107736)) (node (lf 135801968418983) (lf 1134993975972691998) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027432081) (lf 1157559253780561928) (lf 14027432081) (lf 14027432081)) (node (lf 131957436039342) (lf 6567788564747913576460) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302559) (lf 900827140340645946) (lf 9224434984231558283314) (lf 1302559)) (node (lf 8389107757) (lf 9298239971626505338924) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1157540562887917588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136356019716278) (lf 7748434229762512535566) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 96218878664843) (lf 7527082309176361648144) (lf 1108000964973756498) (lf 96218878664843)) (node (lf 117111747322053) (lf 837769594705231926) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 1157536166317735978) (lf 14832853149) (lf 14832853149)) (node (lf 1056895) (lf 882786897804951572) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 110512261177481) (lf 3326217) (lf 747682207518474266) (lf 110512261177481)) (node (lf 12684992683) (lf 9298140877041540218896) (lf 12684992683) (lf 12684992683)) (node (lf 99135754527527676485877828) (lf 8855355991966666555450) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967038159) (lf 1062947379399721010) (lf 14967038159) (lf 14967038159))) (node (node (lf 26939175854093) (lf 3195205) (lf 7305793449980110340134) (lf 26939175854093)) (node (lf 1378133375436881971) (lf 981870489130188828) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 44535523139655) (lf 9150666041026793046100) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 135250735710312) (lf 16846250187) (lf 16846250187))) (node (node (lf 6107144219) (lf 3309947) (lf 9076743933653255077930) (lf 6107144219)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158293) (lf 1157540562351046668) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 7748515293456293724172) (lf 16577880275) (lf 16577880275))) (node (node (lf 270361) (lf 1080983770423492698) (lf 1098986069003403332) (lf 270361)) (node (lf 8523341879) (lf 9297996778346138517550) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 1157536165243994138) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 9002956941965119864846) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 7453250302387237781643) (lf 3424537) (lf 9002812833374113513498) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 7527172385566955733016) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033081294923) (lf 1116994970625966138) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 1071964474259128388) (lf 1810649) (lf 1810649))) (node (node (lf 7674566190327676371080) (lf 3260747) (lf 909818391173873702) (lf 7674566190327676371080)) (node (lf 12416622771) (lf 8043591150937750011934) (lf 12416622771) (lf 12416622771)) (node (lf 131406606491851) (lf 9298276037806919712880) (lf 131406606491851) (lf 131406606491851)) (node (lf 130307900154029) (lf 7305604282303086018568) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 981871590655615114) (lf 900827137522073616) (lf 9224254840246463135794) (lf 981871590655615114)) (node (lf 138001394393267) (lf 819749698637578284) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510330671253) (lf 1157516373229092878) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706483601589) (lf 1107962482066784268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30239724216359) (lf 7600761199080276983824) (lf 9002956972751445442630) (lf 30239724216359)) (node (lf 466993) (lf 954858786970566702) (lf 466993) (lf 466993)) (node (lf 138003542139035) (lf 1157518573862993958) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084797) (lf 9002704743684521541652) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 112711552966797) (lf 3211559) (lf 945840591123136538) (lf 112711552966797)) (node (lf 131403384938639) (lf 711654511487467548) (lf 131403384938639) (lf 131403384938639)) (node (lf 8634058124478159274122) (lf 981894678385999944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 133056612303042) (lf 1071965573770756166) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 99516339658901) (lf 3318163) (lf 9003074048749571244070) (lf 99516339658901)) (node (lf 11437260579666835947558) (lf 8855364983772758523934) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5436448841) (lf 765700456466169864) (lf 5436448841) (lf 5436448841)) (node (lf 7584210991) (lf 9076689871766028861448) (lf 7584210991) (lf 7584210991))) (node (node (lf 121506572230805) (lf 954870333990141982) (lf 8707809056576439468082) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 8043708252224643252268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804250415303) (lf 1107974028549603342) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 7453232281387094294542) (lf 8523817079) (lf 8523817079))) (node (node (lf 97318121824393) (lf 7600833256674315042832) (lf 9076743951245441122378) (lf 97318121824393)) (node (lf 2105505) (lf 8043681235024925491252) (lf 2105505) (lf 2105505)) (node (lf 6241869909) (lf 1157559255793827878) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 765693307493105684) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 96216999387275) (lf 3277107) (lf 7748398214159633039398) (lf 96216999387275)) (node (lf 7583703081) (lf 8043618171436002656284) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629963) (lf 981896877409255500) (lf 130306960629963) (lf 130306960629963)) (node (lf 581671) (lf 1126010968322555978) (lf 581671) (lf 581671))) (node (node (lf 1253401) (lf 3482023) (lf 7748515309948968140842) (lf 1253401)) (node (lf 16577454263) (lf 783718702595293224) (lf 16577454263) (lf 16577454263)) (node (lf 8855378520966094717072) (lf 725157614727577612) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695729) (lf 747674510937079820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551816850933027127310) (lf 954873085252239432) (lf 7748524331441874059332) (lf 10551816850933027127310)) (node (lf 12685107357) (lf 1135001672554086444) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 1157555956050935828) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393833) (lf 9002812826777043746830) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 102816082649227) (lf 7600896307069098344464) (lf 9076870056433054236754) (lf 102816082649227)) (node (lf 1026932878649893058) (lf 954863185017077814) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980353229) (lf 1157554858015686698) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 891794097059708948) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 1589386) (lf 3318163) (lf 945837292588253204) (lf 1589386)) (node (lf 1053944579064422538) (lf 7527172381168909221904) (lf 1126029657402867816) (lf 1053944579064422538)) (node (lf 1468220762757857351) (lf 1080963974583681078) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087631) (lf 1157562554597195818) (lf 6376087631) (lf 6376087631))) (node (node (lf 96217938911371) (lf 3506487) (lf 9224137740059081523238) (lf 96217938911371)) (node (lf 16174686383) (lf 7822338307344378200092) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629957) (lf 1117004866230616140) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 1071972170840522834) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268876937) (lf 3309941) (lf 7453376411968333201450) (lf 10268876937)) (node (lf 8120639543) (lf 9150422822457658785832) (lf 8120639543) (lf 8120639543)) (node (lf 120410953392339) (lf 747686058225090572) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107185) (lf 9076563773175485513740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579279) (lf 954875284275494988) (lf 9076689904751377694788) (lf 10671579279)) (node (lf 12684992669) (lf 6863008546213539004462) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 747686059164614682) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 882783599270068238) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 109962438312073) (lf 3326221) (lf 6567806586843004485658) (lf 109962438312073)) (node (lf 11879686285) (lf 1134986279391297552) (lf 11879686285) (lf 11879686285)) (node (lf 119310502125765) (lf 9298086856935755857978) (lf 119310502125765) (lf 119310502125765)) (node (lf 778321) (lf 1107983375673507890) (lf 778321) (lf 778321))) (node (node (lf 82209907356971112272592904) (lf 3162439) (lf 9002893904764476096550) (lf 82209907356971112272592904)) (node (lf 102266796671155) (lf 8043537107742221467678) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232104501263) (lf 1135023662786642004) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930637) (lf 1157559260491448428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6107389979) (lf 3473789) (lf 9076861027243566923818) (lf 6107389979)) (node (lf 1531963) (lf 9298239969427482083368) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 1157555955514064908) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 8707754992490189996044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319057) (lf 136352529105016) (lf 9076897070334237114436) (lf 1319057)) (node (lf 12819325103) (lf 7600977388355065577518) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 1062938033081122842) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067032763) (lf 1107963581578412046) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 42334217805837) (lf 3391773) (lf 9076680874462378754074) (lf 42334217805837)) (node (lf 131403519221931) (lf 981868290106933272) (lf 131403519221931) (lf 131403519221931)) (node (lf 129206509478091) (lf 9298077857433082495048) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105561) (lf 1157562556342026308) (lf 2105561) (lf 2105561))) (node (node (lf 417813) (lf 3359055) (lf 8707809049979369701414) (lf 417813)) (node (lf 16443154611) (lf 9297996769550045495326) (lf 16443154611) (lf 16443154611)) (node (lf 131406606491791) (lf 88521021857818) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057627309) (lf 7305712368694143107080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15944730714125) (lf 954870333587488792) (lf 8781541989675883348018) (lf 15944730714125)) (node (lf 105015911276699) (lf 9297996777246626889772) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003002018649834406036) (lf 1157533965415399438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641074869) (lf 7305577264003856629774) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11678318759) (lf 6862900443329807499280) (lf 1098987168515031110) (lf 11678318759)) (node (lf 1564833) (lf 981880384734838830) (lf 1564833) (lf 1564833)) (node (lf 138003676356763) (lf 1157533967026012198) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658419804) (lf 7305658332095684329492) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 918828892453732493) (lf 3195179) (lf 9224317877447106904090) (lf 918828892453732493)) (node (lf 8781505959783715651726) (lf 8043555121041219354652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59929625469003) (lf 1135017065716875336) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007269) (lf 1157562556476244038) (lf 2007269) (lf 2007269))) (node (node (lf 116558702772373) (lf 3514795) (lf 9224480013630762303526) (lf 116558702772373)) (node (lf 12416639143) (lf 9298140884738121613342) (lf 12416639143) (lf 12416639143)) (node (lf 7583965201) (lf 1157533965012746248) (lf 7583965201) (lf 7583965201)) (node (lf 8523735087) (lf 1107960283043528712) (lf 8523735087) (lf 8523735087))) (node (node (lf 121506572181645) (lf 900827139535339566) (lf 1062947375842918450) (lf 121506572181645)) (node (lf 4094124085) (lf 8855401020266358947884) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 1157516373631746068) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 9002758783581515202574) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400875) (lf 7379481334988652527632) (lf 1107996566927245386) (lf 1400875)) (node (lf 1728707) (lf 9150666023434607001652) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 801734202965245994) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663455) (lf 7748434233061047418900) (lf 69827243663455) (lf 69827243663455))))) (node (node (node (node (lf 40134926016521) (lf 3482023) (lf 1107966880113295380) (lf 40134926016521)) (node (lf 11068316686594672508940) (lf 8043699229632225706000) (lf 1126034055449444456) (lf 11068316686594672508940)) (node (lf 117661570228418) (lf 7527172404258653405242) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376054815) (lf 1157533967831318578) (lf 6376054815) (lf 6376054815))) (node (node (lf 783713206245908618) (lf 3408193) (lf 7748434242956652068902) (lf 783713206245908618)) (node (lf 11879653521) (lf 918820094346887196) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898132676) (lf 9298239990318203011150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1108000967859552338) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 3449251) (lf 8781541985277836836906) (lf 101715094446217)) (node (lf 8120639529) (lf 7822320299542938452008) (lf 8120639529) (lf 8120639529)) (node (lf 981902380739748034) (lf 1157522970164740108) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153054011731607728) (lf 7748434228663000907788) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 122608365592731) (lf 963883583041880142) (lf 945863680867319876) (lf 122608365592731)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 801729254693158938) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 8781541969884674048014) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13624254603) (lf 3408145) (lf 7231925402294775332890) (lf 13624254603)) (node (lf 15906218125) (lf 756688308737998872) (lf 15906218125) (lf 15906218125)) (node (lf 972891882211819716) (lf 9150566947541339553850) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 663585) (lf 1157533969039278148) (lf 663585) (lf 663585))) (node (node (lf 79724190736521) (lf 3424585) (lf 891803992664358950) (lf 79724190736521)) (node (lf 133053390700723) (lf 8043555122140730982430) (lf 133053390700723) (lf 133053390700723)) (node (lf 114912858300615) (lf 1135024762298269782) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868428) (lf 1157560360137310318) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 102814874558603) (lf 3383707) (lf 7305793456577180106802) (lf 102814874558603)) (node (lf 32439015923739) (lf 1134999473530830888) (lf 32439015923739) (lf 32439015923739)) (node (lf 134704470319301) (lf 1125988426924900364) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 909804097522712588) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15369412781) (lf 8043465042451602014224) (lf 8781560015069509140550) (lf 15369412781)) (node (lf 12819226783) (lf 8043708253324154880046) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357961242) (lf 1098966830100152346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135045111048913082) (lf 6125012668180596998164) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 112709673787531) (lf 3522845) (lf 891797395594592282) (lf 112709673787531)) (node (lf 96218744414351) (lf 1116976278928293912) (lf 96218744414351) (lf 96218744414351)) (node (lf 129206375243915) (lf 7896161336625625464904) (lf 129206375243915) (lf 129206375243915)) (node (lf 9445732885817342951584) (lf 1157540566243360838) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 679987) (lf 3293523) (lf 9224317884044176670758) (lf 679987)) (node (lf 134702591025301) (lf 8043681222930297585694) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092566125297806) (lf 141303619682337) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 8781451894593591590920) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51129237069837) (lf 918841536836894748) (lf 7748542335944778924082) (lf 51129237069837)) (node (lf 138001528610971) (lf 7822338316140471222316) (lf 138001528610971) (lf 138001528610971)) (node (lf 1761367) (lf 88520216346638) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 9076464695083194810382) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727112241161) (lf 8043492064049366286352) (lf 9076861042636729712710) (lf 57727112241161)) (node (lf 1548449) (lf 9298276001523035996206) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 1157540564095877158) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 8781397857995132813332) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 43433863553039) (lf 3326251) (lf 1107970178648178714) (lf 43433863553039)) (node (lf 3288719401) (lf 7527055294175667142684) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114897932) (lf 927853681880711244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860231) (lf 1157554860163170378) (lf 860231) (lf 860231))) (node (node (lf 14429708441) (lf 3309933) (lf 7748434245155675324458) (lf 14429708441)) (node (lf 12819292339) (lf 1080950780444147742) (lf 12819292339) (lf 12819292339)) (node (lf 14027448465) (lf 1157554855733985288) (lf 14027448465) (lf 14027448465)) (node (lf 131957436268750) (lf 7748299120674179547148) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 8117414157133615939732) (lf 927848737836482614) (lf 1125997771565629490) (lf 8117414157133615939732)) (node (lf 4094074909) (lf 9298140892434703007788) (lf 4094074909) (lf 4094074909)) (node (lf 14967038151) (lf 1157533965818052628) (lf 14967038151) (lf 14967038151)) (node (lf 136905775308983) (lf 7231925395697705566222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 163831125213227) (lf 8855220860888101011472) (lf 1062964968028962898) (lf 163831125213227)) (node (lf 178125984563269) (lf 1135006070600597556) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853205) (lf 891806195512819754) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186097745982) (lf 9002812830075578630164) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1188989886728962057) (lf 3178761) (lf 7305658335394219212826) (lf 1188989886728962057)) (node (lf 11879686315) (lf 8855364976076177129488) (lf 11879686315) (lf 11879686315)) (node (lf 40136939708425) (lf 9298059835337991585850) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070935) (lf 1157540564901183538) (lf 14967070935) (lf 14967070935))) (node (node (lf 927837191354310794) (lf 3522881) (lf 9002812839971183280166) (lf 927837191354310794)) (node (lf 32439284441139) (lf 8855419025868775440412) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854107422429315212) (lf 1135020364251758670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 130852689133672) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673631771) (lf 3219847) (lf 909820590197129258) (lf 32437673631771)) (node (lf 12416639129) (lf 918826691416653864) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 909815644810723340) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9002812825677532119052) (lf 16443662547) (lf 16443662547))) (node (node (lf 1318945) (lf 981901280086278228) (lf 9224317900536851087428) (lf 1318945)) (node (lf 8523341883) (lf 8043618181331607306286) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 891801247240732698) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 945833994053369870) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 11476885643) (lf 3522833) (lf 801725403047018522) (lf 11476885643)) (node (lf 25841409253391) (lf 8043618169236979400728) (lf 25841409253391) (lf 25841409253391)) (node (lf 972891882211819656) (lf 9298239979323086733370) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827025) (lf 107762944901188) (lf 1827025) (lf 1827025))) (node (node (lf 114908697043081) (lf 3162443) (lf 9076689888258703278118) (lf 114908697043081)) (node (lf 11363464596172608782356) (lf 8043564129339985739806) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609439695047) (lf 9298276025712291807322) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873069) (lf 1157562559697469558) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 120407194820747) (lf 3506559) (lf 8707746006181656166450) (lf 120407194820747)) (node (lf 94905178124558541550665754) (lf 9297942734051098345516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311307415701) (lf 725164211931660302) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675407238955171892) (lf 9076743917160580661260) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 15302295720) (lf 6420169578360718196752) (lf 945864780378947654) (lf 15302295720)) (node (lf 516145) (lf 8855392014166615818286) (lf 516145) (lf 516145)) (node (lf 121510733439131) (lf 1125988427864424474) (lf 121510733439131) (lf 121510733439131)) (node (lf 1130536563082215610) (lf 7305604288900155785236) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 95118293082253) (lf 3473695) (lf 7748542322750639390746) (lf 95118293082253)) (node (lf 131403384971407) (lf 6862900449926877265948) (lf 131403384971407) (lf 131403384971407)) (node (lf 8634058124478226456770) (lf 963880279876485192) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990891) (lf 141300532576326) (lf 1990891) (lf 1990891))) (node (node (lf 29139004497941) (lf 3359067) (lf 1107976775717945382) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 9298077834343338311710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465229) (lf 1157506477221642248) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736230924) (lf 900827138461597726) (lf 9002920932959310135346) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 9150503889449974857772) (lf 138001260044443) (lf 138001260044443)) (node (lf 119311441748167) (lf 1071945231530573838) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298262528114529304756) (lf 6567788565847425204238) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879653543) (lf 6862963493724590800912) (lf 945866979402203210) (lf 11879653543)) (node (lf 2105529) (lf 819754096684089396) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029609626) (lf 1157554857747251238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 7231889370199221420052) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1216014783430656015) (lf 3506477) (lf 6567806593440074252326) (lf 1216014783430656015)) (node (lf 3288702993) (lf 783712105525526556) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849541) (lf 8855419052257054507084) (lf 121509793849541) (lf 121509793849541)) (node (lf 909351) (lf 1157559258209747018) (lf 909351) (lf 909351))) (node (node (lf 14362591384) (lf 3408241) (lf 9076599818465178959914) (lf 14362591384)) (node (lf 16577388723) (lf 7600842277067709333544) (lf 16577388723) (lf 16577388723)) (node (lf 16174948553) (lf 1107974028146950152) (lf 16174948553) (lf 16174948553)) (node (lf 131407344681134) (lf 7231871351402665394188) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 34636696870927) (lf 954870335869190202) (lf 9076870038840868192306) (lf 34636696870927)) (node (lf 8389107741) (lf 1080958477025542188) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 141297177133076) (lf 1777753) (lf 1777753)) (node (lf 1117028513516011702) (lf 801718805977251854) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102815948431499) (lf 819734305474789392) (lf 1126015363751673938) (lf 102815948431499)) (node (lf 125907840344261) (lf 900819989488533558) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 945849391041364010) (lf 14832804045) (lf 14832804045)) (node (lf 1056893) (lf 9076680871163843870740) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 110512261243017) (lf 3178765) (lf 8707610884998695272474) (lf 110512261243017)) (node (lf 11611234445) (lf 981863892060422160) (lf 11611234445) (lf 11611234445)) (node (lf 99135164195684672269221896) (lf 9298077849736501100602) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967038111) (lf 1157554858552557618) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898509) (lf 3227973) (lf 7453367402570055188518) (lf 44531361898509)) (node (lf 102816619602099) (lf 9150666010240467468316) (lf 102816619602099) (lf 102816619602099)) (node (lf 52232104534087) (lf 9298239993616737894484) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846250155) (lf 141303753916520) (lf 16846250155) (lf 16846250155))) (node (node (lf 50031738724379) (lf 3375485) (lf 1071950177185366058) (lf 50031738724379)) (node (lf 16711622837) (lf 954855488435683368) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 88520082128908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 882782499758440460) (lf 16577880243) (lf 16577880243))) (node (node (lf 270353) (lf 1135026965952036954) (lf 1107993268392362052) (lf 270353)) (node (lf 4228243487) (lf 837765196658720814) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195859) (lf 945844442769276954) (lf 67626341195859) (lf 67626341195859)) (node (lf 1702428837122097210) (lf 9076743918260092289038) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 1155085) (lf 3473689) (lf 9076599809669085937690) (lf 1155085)) (node (lf 61026049777679) (lf 900803496814116888) (lf 61026049777679) (lf 61026049777679)) (node (lf 181424653697099) (lf 1135009369135480890) (lf 181424653697099) (lf 181424653697099)) (node (lf 1810641) (lf 1157555959272161348) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850316) (lf 3293515) (lf 8781559997477323096102) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 8043600158137004769310) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405532717199) (lf 1117024657439916144) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 693629116385280008) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 981886983952629915) (lf 918841536031588368) (lf 7453376416366379712562) (lf 981886983952629915)) (node (lf 103916399583387) (lf 7527109346167288709164) (lf 103916399583387) (lf 103916399583387)) (node (lf 134705007206549) (lf 1157518572252381198) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 1125976880844701708) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1324087980348211239) (lf 8043483056850111528976) (lf 9076743949046417866822) (lf 1324087980348211239)) (node (lf 96718788214909369626001440) (lf 9150548926545760272430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 801732003941990438) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019293) (lf 9076491719979493965844) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 774704907479523466) (lf 3424553) (lf 8707809043382299934746) (lf 774704907479523466)) (node (lf 131404458745999) (lf 756690507761254428) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 16443613413) (lf 1157555959406379078) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525703317) (lf 3375457) (lf 9076861025044543668262) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 8043735266125826129950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583965261) (lf 801729253485199368) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 7748542312855034740744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 103914386186381) (lf 981891931754414110) (lf 8781596032871411892274) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 8855364991469339918380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384967) (lf 1157560353694859278) (lf 14564384967) (lf 14564384967)) (node (lf 69827109511255) (lf 7748380186566983991310) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101716168335497) (lf 7822194185559232315408) (lf 9224317903835385970762) (lf 101716168335497)) (node (lf 9445588753034933305504) (lf 900818889976905780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 1107976778603741222) (lf 8389369947) (lf 8389369947)) (node (lf 9445872510601273245884) (lf 9076563777573532024852) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 113809185431691) (lf 3391797) (lf 765703203097755686) (lf 113809185431691)) (node (lf 7583703057) (lf 9297996768450533867548) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 9150666036628746534988) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121098345) (lf 1157562556744679498) (lf 8121098345) (lf 8121098345))) (node (node (lf 48932092846101) (lf 3506545) (lf 882798992432857130) (lf 48932092846101)) (node (lf 16577388711) (lf 819747499614322728) (lf 16577388711) (lf 16577388711)) (node (lf 1728595) (lf 1157503178955145228) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 8707610877302113878028) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10551960966121102983182) (lf 981894683016511560) (lf 891820485338775620) (lf 10551960966121102983182)) (node (lf 16980091067) (lf 7822230230848925761582) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 1157559254585868308) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077785) (lf 9076599803072016171022) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 837765199746654346) (lf 7822257235954015617040) (lf 9224480037820018114642) (lf 837765199746654346)) (node (lf 1026937276696404162) (lf 963870384271835190) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14832738461) (lf 1157555957527330858) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 8781541973183208931348) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 1122313) (lf 3350935) (lf 8781596016378737475604) (lf 1122313)) (node (lf 1417261) (lf 7600959357463881646096) (lf 1099009158747635816) (lf 1417261)) (node (lf 118211393167559) (lf 9298276005921082507318) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604059) (lf 882803394304573490) (lf 8523604059) (lf 8523604059))) (node (node (lf 113810124955787) (lf 3522875) (lf 7231925408891845099558) (lf 113810124955787)) (node (lf 11879686313) (lf 8043699236229295472668) (lf 11879686313) (lf 11879686313)) (node (lf 121509793800333) (lf 1135019264740130892) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 1157555960211685458) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12416393365) (lf 3252619) (lf 7748524317148222898218) (lf 12416393365)) (node (lf 3825639449) (lf 9297996775047603634216) (lf 3825639449) (lf 3825639449)) (node (lf 133605092925651) (lf 1157516373094875148) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837136) (lf 7231925394598193938444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12819095707) (lf 981896882039767116) (lf 9224263857341322543172) (lf 12819095707)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 1157516374034399258) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 8781532962685419290638) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9597722763) (lf 3162383) (lf 7231889373497756303386) (lf 9597722763)) (node (lf 15906250925) (lf 8043483061248158040088) (lf 15906250925) (lf 15906250925)) (node (lf 110514274869385) (lf 927843786276061242) (lf 110514274869385) (lf 110514274869385)) (node (lf 761945) (lf 1157560356110778418) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072140) (lf 3211591) (lf 9076680881059448520742) (lf 82209907429036952849072140)) (node (lf 1089973376620331187) (lf 6862963501421172195358) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197523471) (lf 1080981566769725526) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 1157560360003092588) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421711769739) (lf 3506557) (lf 9224434979833511772202) (lf 87421711769739)) (node (lf 67624059232299) (lf 1080956278002286632) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311307530389) (lf 1157559254048997388) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 8781541968785162420236) (lf 2007157) (lf 2007157))) (node (node (lf 12148121769) (lf 138551552360572) (lf 7748542346939895201862) (lf 12148121769)) (node (lf 12819325087) (lf 8855355985369596788782) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 1157554856941944858) (lf 67626072694811) (lf 67626072694811)) (node (lf 138005018534075) (lf 1125977980356329486) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1207006484530069517) (lf 3440925) (lf 9224254827052323602458) (lf 1207006484530069517)) (node (lf 97318524477583) (lf 9150666008041444212760) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813212455051) (lf 918844283602698312) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777825) (lf 909835987185123398) (lf 1777825) (lf 1777825))) (node (node (lf 679957) (lf 3162451) (lf 8781596026274342125606) (lf 679957)) (node (lf 134702322573461) (lf 837756400565698590) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297862) (lf 17247830049) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 7453286321284087955464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 33537051025429) (lf 981891931351760920) (lf 9002902918560800620594) (lf 33537051025429)) (node (lf 138001528610995) (lf 837764097147093036) (lf 138001528610995) (lf 138001528610995)) (node (lf 9002984002601856041108) (lf 909815644944941070) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 7748299121773691174926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12215189671) (lf 7379409277394614468624) (lf 1107994367903989830) (lf 12215189671)) (node (lf 2105535) (lf 9150666020136072118318) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 909818394999078950) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 7748380189865518874644) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1171471) (lf 3244331) (lf 1062934181703385114) (lf 1171471)) (node (lf 8781505959783715618958) (lf 9297933718055750565916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710733) (lf 8043708269816829296716) (lf 59928551710733) (lf 59928551710733)) (node (lf 1876165) (lf 1157540566511796298) (lf 1876165) (lf 1876165))) (node (node (lf 116560313385109) (lf 3539297) (lf 7231925411090868355114) (lf 116560313385109)) (node (lf 135802102669479) (lf 981871588641816606) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448525) (lf 88519813693448) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 6124958620587021942796) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 121508719730837) (lf 927848737299611694) (lf 1071954575231877170) (lf 121508719730837)) (node (lf 4094124077) (lf 9298122878036193493036) (lf 4094124077) (lf 4094124077)) (node (lf 14430134471) (lf 801729254290505748) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 9076545759876487626766) (lf 8523800631) (lf 8523800631))) (node (node (lf 32438747504683) (lf 7527055287578597376016) (lf 1126010965705162826) (lf 32438747504683)) (node (lf 1613893) (lf 1080962875072053300) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 1157522972178006058) (lf 8389369933) (lf 8389369933)) (node (lf 69827243663423) (lf 801722104512135188) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 40134926082057) (lf 3514795) (lf 6272640667264605274138) (lf 40134926082057)) (node (lf 11068532865974057410602) (lf 9298077826646756917264) (lf 1126035154961088616) (lf 11068532865974057410602)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 8523604047) (lf 909824992068845618) (lf 8523604047) (lf 8523604047))) (node (node (lf 927828394321764490) (lf 3440961) (lf 801732000116785190) (lf 927828394321764490)) (node (lf 16174686377) (lf 8043708243428550230044) (lf 16174686377) (lf 16174686377)) (node (lf 8117504253868195217548) (lf 1080977168723214414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 1157560358258262098) (lf 16846266603) (lf 16846266603))) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 9002902914162754109482) (lf 7969822190145161560200)) (node (lf 8120639513) (lf 8855337967672552390696) (lf 8120639513) (lf 8120639513)) (node (lf 1089988771796639938) (lf 882794047046451212) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153054011597390000) (lf 801717706465624076) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12819095695) (lf 981897981551394894) (lf 8707809066472044118084) (lf 12819095695)) (node (lf 4228341815) (lf 9150404811357684154414) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1157522971104264218) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315055288) (lf 9002902898769591320590) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 10403045515) (lf 3440913) (lf 7305712378589747757082) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 7527046284777389129752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 9298140900131284402234) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 106390194915959185433296928) (lf 909834887673495620) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 97316511015053) (lf 3457353) (lf 8707755006783841157158) (lf 97316511015053)) (node (lf 1482805) (lf 8855211861385427648542) (lf 1482805) (lf 1482805)) (node (lf 131405666967755) (lf 9150666044325327929434) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639371844329504812) (lf 1157562559160598638) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 120407060603019) (lf 3408255) (lf 7453367409167124955186) (lf 120407060603019)) (node (lf 67623924949035) (lf 7527055302971760164908) (lf 67623924949035) (lf 67623924949035)) (node (lf 117112149942421) (lf 1157562552583929868) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 945832894541742092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12081004712) (lf 684626316653428752) (lf 9002920943954426413126) (lf 12081004712)) (node (lf 860289795624386718) (lf 8855364992568851546158) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 104576584825608357357895706) (lf 1157559254988521498) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135045111048782010) (lf 6272586620770541846548) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 95118293049483) (lf 3359007) (lf 8781541976481743814682) (lf 95118293049483)) (node (lf 131403384971431) (lf 1134990677437808664) (lf 131403384971431) (lf 131403384971431)) (node (lf 129207314800843) (lf 8855392028460266979400) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925349) (lf 108858631045153) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3391829) (lf 1062940778773151782) (lf 1220629)) (node (lf 12685058197) (lf 7600977379558972555294) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092566125265038) (lf 141304022384673) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 9002812823478508863496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85835946946058649289785356) (lf 954870333855924252) (lf 909824988243640370) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 7896125292435443646508) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641470535) (lf 141296774479886) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618513076) (lf 6125012664882062114830) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10920724719606218145800) (lf 756683910691487760) (lf 9076870049835984470086) (lf 10920724719606218145800)) (node (lf 2105533) (lf 1116988373556199470) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675210) (lf 91270270484518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 9002758786880050085908) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 43433863667727) (lf 3375405) (lf 1125984577426096154) (lf 43433863667727)) (node (lf 3288719377) (lf 7600842270470639566876) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 9298113888429124780108) (lf 114912724082885) (lf 114912724082885)) (node (lf 860199) (lf 1071967772794011722) (lf 860199) (lf 860199))) (node (node (lf 14429905049) (lf 3342701) (lf 801734199140040746) (lf 14429905049)) (node (lf 135802505322675) (lf 9298275992726942973982) (lf 135802505322675) (lf 135802505322675)) (node (lf 14027432137) (lf 1071945231127920648) (lf 14027432137) (lf 14027432137)) (node (lf 131957436268718) (lf 693631315408535564) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 8117414157133615939724) (lf 954870335600754742) (lf 8781713126461723738162) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 981879285223211052) (lf 8389107765) (lf 8389107765)) (node (lf 16577716439) (lf 1157536164841340948) (lf 16577716439) (lf 16577716439)) (node (lf 135805995245751) (lf 7305712371992677990414) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 163831125229611) (lf 783705508455759888) (lf 1071972167417921618) (lf 163831125229611)) (node (lf 178126521434181) (lf 8043618185729653817398) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853197) (lf 1157533967294447658) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711701987074490430) (lf 9076599806370551054356) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 92919001391241) (lf 3211529) (lf 7453232287984164061210) (lf 92919001391241)) (node (lf 97318390292621) (lf 8043735258429244735504) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 900822188511789114) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967070927) (lf 97867340251186) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 3547567) (lf 9076599816266155704358) (lf 1187857)) (node (lf 3959857203) (lf 9150566931048665137180) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898083468) (lf 9298140914424935563348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 141303216980072) (lf 16040943819) (lf 16040943819))) (node (node (lf 50029859676187) (lf 3244411) (lf 9076707904856236048426) (lf 50029859676187)) (node (lf 16711622839) (lf 8855392010868080934952) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 1157536164304470028) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 9076599801972504543244) (lf 16443662515) (lf 16443662515))) (node (node (lf 270367) (lf 1117009268907638868) (lf 1062957271447568452) (lf 270367)) (node (lf 4228309039) (lf 8855274920576303972398) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 1157533966220705818) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 8707809036785230168078) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 13624369291) (lf 3375385) (lf 8707664928194223816730) (lf 13624369291)) (node (lf 61026049810471) (lf 9297996766251510611992) (lf 61026049810471) (lf 61026049810471)) (node (lf 972891882211803272) (lf 1080966173606936634) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105567) (lf 141300398358596) (lf 2105567) (lf 2105567))) (node (node (lf 114910844559497) (lf 3195211) (lf 9224263840848648126502) (lf 114910844559497)) (node (lf 11363716799950966136882) (lf 8855220868584682405918) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 131405532717255) (lf 1117012562812010586) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639757) (lf 6567707497755597504520) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 120409073901723) (lf 3539327) (lf 8781532982476628590642) (lf 120409073901723)) (node (lf 103916399648939) (lf 783720901618548780) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704738771093) (lf 1157509776159227918) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 1071933684510949388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15302295724) (lf 6862891436130552741904) (lf 8707809067571555745862) (lf 15302295724)) (node (lf 499761) (lf 9150539919346505515054) (lf 499761) (lf 499761)) (node (lf 138003542139083) (lf 1157562553523453978) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 7748326146669990330388) (lf 2072701) (lf 2072701)))) (node (node (node (lf 112710479126669) (lf 3490079) (lf 909811794104107034) (lf 112710479126669)) (node (lf 105015105872015) (lf 7600770212876601507868) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634004080183119200394) (lf 9150566955237920948296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925315) (lf 1062958374515998790) (lf 1925315) (lf 1925315))) (node (node (lf 46731190542357) (lf 3391835) (lf 1125991174495862822) (lf 46731190542357)) (node (lf 1499191) (lf 918821193858514974) (lf 1499191) (lf 1499191)) (node (lf 7583965263) (lf 725164211529007112) (lf 7583965263) (lf 7583965263)) (node (lf 8523751535) (lf 7748524298456525225992) (lf 8523751535) (lf 8523751535))) (node (node (lf 86322065875085) (lf 918841536971112478) (lf 9076707909254282559538) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 9298077842039919706156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 135804250415315) (lf 1157555955648282638) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040562678857908) (lf 7231871352502177021966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416524455) (lf 7379472327789397770256) (lf 8707809069770579001418) (lf 12416524455)) (node (lf 1450145) (lf 8043618184630142189620) (lf 1450145) (lf 1450145)) (node (lf 9224362949183415074970) (lf 1071947981584711718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131196) (lf 7305676346494193844244) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1216014783430770703) (lf 3359023) (lf 7231889380094826070054) (lf 1216014783430770703)) (node (lf 7583703085) (lf 819740902544556060) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871749) (lf 9150566957436944203852) (lf 130305886871749) (lf 130305886871749)) (node (lf 974919) (lf 1107996569813041226) (lf 974919) (lf 974919))) (node (node (lf 14362787992) (lf 3441009) (lf 9224173771055123808298) (lf 14362787992)) (node (lf 12819292327) (lf 8043564134837543878696) (lf 12819292327) (lf 12819292327)) (node (lf 14027399313) (lf 1157560353292206088) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 7305658327697637818380) (lf 1974385) (lf 1974385))) (node (node (lf 52228882915343) (lf 981891933633462330) (lf 9224471013028577312818) (lf 52228882915343)) (node (lf 12685107381) (lf 9298276000423524368428) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 1157554856539291668) (lf 5973401685) (lf 5973401685)) (node (lf 136356019486902) (lf 8707664921597154050062) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 129205167038635) (lf 7379535378184181071888) (lf 8781713144053909782610) (lf 129205167038635)) (node (lf 8412670172896167502018) (lf 918834387998048310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353237) (lf 1157540564364312618) (lf 16980353237) (lf 16980353237)) (node (lf 1056889) (lf 7453376399873705295892) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 92369178460297) (lf 3195149) (lf 8781397861293667696666) (lf 92369178460297)) (node (lf 15906218155) (lf 9150666003643397701648) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877768) (lf 918836587021303866) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 1071954578654478386) (lf 14966972575) (lf 14966972575))) (node (node (lf 26939175854089) (lf 3260741) (lf 7748515307749944885286) (lf 26939175854089)) (node (lf 133602945179827) (lf 1080949680932519964) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197556295) (lf 1080980467258097748) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 141304022384744) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959676955) (lf 3391869) (lf 1098971775352242218) (lf 3959676955)) (node (lf 12416524441) (lf 9298140890235679752232) (lf 12416524441) (lf 12416524441)) (node (lf 102762089264516544363790356) (lf 141296640262156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315731) (lf 7453376395475658784780) (lf 16846315731) (lf 16846315731))) (node (node (lf 1319071) (lf 119859854688346) (lf 1126007667170279492) (lf 1319071)) (node (lf 8523341871) (lf 7600959373956556062766) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 1157540563290570778) (lf 52232909840411) (lf 52232909840411)) (node (lf 1702429936633724986) (lf 9224317870850037137422) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 24740957921293) (lf 3490073) (lf 9224173762259030786074) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 918817895323631640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 181425459003467) (lf 7600977402648716738632) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105565) (lf 1157559257807093828) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252850312) (lf 3342667) (lf 9076707902657212792870) (lf 7674638256168252850312)) (node (lf 12685058227) (lf 819742002056183838) (lf 12685058227) (lf 12685058227)) (node (lf 131406606491847) (lf 1135039055949430896) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057823917) (lf 6567788562548890320904) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 981886983818403978) (lf 927848735286345744) (lf 7748524321546269409330) (lf 981886983818403978)) (node (lf 138001394393259) (lf 7600896322462261133356) (lf 138001394393259) (lf 138001394393259)) (node (lf 134704470204565) (lf 801729253887852558) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 9076870017950147264524) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100617059377319) (lf 8855139796094808195088) (lf 9224317901636362715206) (lf 100617059377319)) (node (lf 1564861) (lf 963865986225324078) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 1157522971909570598) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732019261) (lf 6272640663966070390804) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 918820095555379338) (lf 3457321) (lf 8781596019677272358938) (lf 918820095555379338)) (node (lf 7010555477762724118670) (lf 6862963500321660567580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132458688581) (lf 1080973870188331080) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676933) (lf 1157559257941311558) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 3408225) (lf 9224434977634488516646) (lf 117110136316053)) (node (lf 11437512784544570728486) (lf 8043744273325080887326) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5436448785) (lf 882794046778015752) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574767) (lf 945830695518486536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121506572230797) (lf 1135014319085289502) (lf 9002956961756329164850) (lf 121506572230797)) (node (lf 9224218816401005428890) (lf 9298086849239174463532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16577667287) (lf 1157562552718147598) (lf 16577667287) (lf 16577667287)) (node (lf 69827109511223) (lf 747675610448707598) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11879653513) (lf 8043555114444149587984) (lf 1062960569982451786) (lf 11879653513)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 6241869853) (lf 1157560355305472038) (lf 6241869853) (lf 6241869853)) (node (lf 69827243729007) (lf 7231925398996240449556) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 96217938927759) (lf 3424565) (lf 8707628905994274553894) (lf 96217938927759)) (node (lf 11879702701) (lf 837755301054070812) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 9298239989218691383372) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161865) (lf 115459526295634) (lf 7584161865) (lf 7584161865))) (node (node (lf 10330573028833030774804) (lf 3539313) (lf 8781532978078582079530) (lf 10330573028833030774804)) (node (lf 9076653869361651925158) (lf 7379535391378320605224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033618231379) (lf 1157506477490077708) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 9076545758776975998988) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10551960982613844549658) (lf 1080973874818842696) (lf 8707755023276515573828) (lf 10551960982613844549658)) (node (lf 12685058221) (lf 9150395804158429397038) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 1107974028952256532) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 9224173755661961019406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1053944579064430763) (lf 8043618164838932889616) (lf 1071986461069115496) (lf 1053944579064430763)) (node (lf 1026937276964839618) (lf 9298140897932261146678) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16980353181) (lf 1157559256062263338) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 9076689878363098628116) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 22541666230281) (lf 3416479) (lf 9076743921558627172372) (lf 22541666230281)) (node (lf 59926672416811) (lf 900799098767605776) (lf 1108016358136594536) (lf 59926672416811)) (node (lf 113263121064130) (lf 1116992771602710582) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087583) (lf 1157532868319674418) (lf 6376087583) (lf 6376087583))) (node (node (lf 113811198697611) (lf 3350935) (lf 7305712385186817523750) (lf 113811198697611)) (node (lf 11879686289) (lf 8855355975473992138780) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 9298140911126400680014) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129453998121) (lf 1098993768604794962) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14563877013) (lf 3408249) (lf 891806191687614506) (lf 14563877013)) (node (lf 8120639541) (lf 837761898123837480) (lf 8120639541) (lf 8120639541)) (node (lf 133605361361107) (lf 1157518572118163468) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837104) (lf 7305712370893166362636) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14966579355) (lf 112163273293900) (lf 7748542345840383574084) (lf 14966579355)) (node (lf 16980091037) (lf 7600878309163263246382) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 765700457674129434) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 7748524301755060109326) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10403029131) (lf 3211535) (lf 7748398207562563272730) (lf 10403029131)) (node (lf 12684992653) (lf 702645113209454616) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 8043735281518988918842) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 1157562555134066738) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072136) (lf 3375433) (lf 7453376409769309945894) (lf 82209907429036952849072136)) (node (lf 133053122248883) (lf 7527046288075924013086) (lf 133053122248883) (lf 133053122248883)) (node (lf 61029271330831) (lf 9298276023513268551766) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129722466349) (lf 1157562559026380908) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 102815008792731) (lf 3539325) (lf 9076897056040585953322) (lf 102815008792731)) (node (lf 34638576115755) (lf 9298275998224501112872) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510330785989) (lf 1107974028415385612) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 9076689873965052117004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369347241) (lf 6346364587667236257808) (lf 909835983359918150) (lf 15369347241)) (node (lf 12819292335) (lf 918829989951537198) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 1071945232335880218) (lf 67626072629275) (lf 67626072629275)) (node (lf 138004481663163) (lf 9076870019049658892302) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1207006484530167821) (lf 3473693) (lf 7453376403172240179226) (lf 1207006484530167821)) (node (lf 131403519221927) (lf 1080947481909264408) (lf 131403519221927) (lf 131403519221927)) (node (lf 129207314784459) (lf 8855365006862502707272) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105553) (lf 1157536168196784198) (lf 2105553) (lf 2105553))) (node (node (lf 417819) (lf 3227987) (lf 9002956955159259398182) (lf 417819)) (node (lf 12416622741) (lf 7527172388865490616350) (lf 12416622741) (lf 12416622741)) (node (lf 8191291231262545068174) (lf 141303082745889) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 7748434226463977652232) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51129237069845) (lf 878288799225069596) (lf 9076689894855773044786) (lf 51129237069845)) (node (lf 105015911211163) (lf 7527172396562072010796) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002017000365523092) (lf 1157536164438687758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 8781316789903305113614) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12215238823) (lf 7526983229984559317008) (lf 1126008766681907270) (lf 12215238823)) (node (lf 1548473) (lf 9298239972726016966702) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 1157536166049300518) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 747678908983590932) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 25840603766799) (lf 3260715) (lf 1071941381092343834) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 774704906270769180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 8855365009061525962828) (lf 59928551661581) (lf 59928551661581)) (node (lf 909417) (lf 141300801011786) (lf 909417) (lf 909417))) (node (node (lf 116560313417877) (lf 3178861) (lf 7305712387385840779306) (lf 116560313417877)) (node (lf 16577405111) (lf 9150666011339979096094) (lf 16577405111) (lf 16577405111)) (node (lf 14027448521) (lf 141296371826696) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 6124985642184786214924) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6936696433977169445004) (lf 954870335063883822) (lf 1098976173398753330) (lf 6936696433977169445004)) (node (lf 4094124061) (lf 963864886713696300) (lf 4094124061) (lf 4094124061)) (node (lf 16577650899) (lf 1157532866306408468) (lf 16577650899) (lf 16577650899)) (node (lf 69826975031351) (lf 9224119712466432475150) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1342104577880981547) (lf 7600842263873569800208) (lf 9076861044835752968266) (lf 1342104577880981547)) (node (lf 46734412161093) (lf 9298276004821570879540) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 882798996258062378) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 8707664924895688933396) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1188989885655154697) (lf 3547567) (lf 6567788572444494970906) (lf 1188989885655154697)) (node (lf 90673421238059478307651596) (lf 918813497277120528) (lf 9076897092324469669996) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 8855337977568157040698) (lf 44535120453701) (lf 44535120453701)) (node (lf 6375989279) (lf 1157536166854606898) (lf 6375989279) (lf 6375989279))) (node (node (lf 927837190414786698) (lf 3473729) (lf 8707664934791293583398) (lf 927837190414786698)) (node (lf 16174686353) (lf 927827293601644572) (lf 16174686353) (lf 16174686353)) (node (lf 8707800064226900869260) (lf 9298276019115222040654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 1157562557281550418) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 3506553) (lf 9076689890457726533674) (lf 1269787)) (node (lf 12416639157) (lf 900812292907139112) (lf 12416639157) (lf 12416639157)) (node (lf 1089990970819895490) (lf 1157532865769537548) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16577896691) (lf 8707664920497642422284) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966841503) (lf 1117005970372755534) (lf 9002956971651933814852) (lf 14966841503)) (node (lf 4228341807) (lf 819750798149206062) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 882794047985975322) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410180837560) (lf 9076689875064563744782) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 11476787339) (lf 3457297) (lf 7453286331179692605466) (lf 11476787339)) (node (lf 1433647) (lf 7600842268271616311320) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 981886981804605498) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1827037) (lf 1157536168062566468) (lf 1827037) (lf 1827037))) (node (node (lf 114908697059469) (lf 3490121) (lf 8781541983078813581350) (lf 114908697059469)) (node (lf 64325524299827) (lf 774706005782396958) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967751) (lf 9298239996915272777818) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441399271468) (lf 1157560360539963508) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 120409073885339) (lf 3441023) (lf 7748515314347014651954) (lf 120409073885339)) (node (lf 67623924949019) (lf 7600842279266732589100) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704470319253) (lf 725160913396727822) (lf 134704470319253) (lf 134704470319253)) (node (lf 1675407239156768852) (lf 8707809035685718540300) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 125356406571176) (lf 5829873768000938803216) (lf 9076707920249398837318) (lf 125356406571176)) (node (lf 516157) (lf 9150512897748741242926) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 1107974029354909722) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135045110511911098) (lf 6567734525950431543316) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 112710479093899) (lf 3408159) (lf 9076689881661633511450) (lf 112710479093899)) (node (lf 105015105904783) (lf 6346391615862070296604) (lf 105015105904783) (lf 105015105904783)) (node (lf 120410416439435) (lf 9150539933640156676168) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990885) (lf 108862456528966) (lf 1990885) (lf 1990885))) (node (node (lf 1946361877) (lf 3424597) (lf 1071947978162110502) (lf 1946361877)) (node (lf 16443220149) (lf 8043699237328807100446) (lf 16443220149) (lf 16443220149)) (node (lf 8781650092016033906830) (lf 1157502079175065608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298226494919463764140) (lf 9076599799773481287688) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85837127663781805736280084) (lf 981891931620196380) (lf 8707773027779420438578) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 8043699245025388494892) (lf 138001260109995) (lf 138001260109995)) (node (lf 65427317907539) (lf 1062938032275816462) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618382004) (lf 7748326143371455447054) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 89464347826477860678582280) (lf 6420241635954756255760) (lf 9076897071433748742214) (lf 89464347826477860678582280)) (node (lf 1515697) (lf 1135002772065714222) (lf 1515697) (lf 1515697)) (node (lf 8191345281055680184474) (lf 141298385092646) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 9076545763175022510100) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1215997190170869775) (lf 3391789) (lf 9076861018447473901594) (lf 1215997190170869775)) (node (lf 7583703087) (lf 8043564128240474112028) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323595) (lf 954875279644983372) (lf 130306155323595) (lf 130306155323595)) (node (lf 974959) (lf 1157555959674814538) (lf 974959) (lf 974959))) (node (node (lf 14429905055) (lf 3285391) (lf 8781451913285289263146) (lf 14429905055)) (node (lf 12282388647) (lf 1116979577463177246) (lf 12282388647) (lf 12282388647)) (node (lf 16174948557) (lf 1157555955245629448) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913600174) (lf 6272640659568023879692) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 8117414157133615890572) (lf 107214598553654) (lf 9076861031641613434930) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 9150666019036560490540) (lf 4094009373) (lf 4094009373)) (node (lf 16577650887) (lf 945844442366623764) (lf 16577650887) (lf 16577650887)) (node (lf 136356019716310) (lf 7453286324582622838798) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 102816082665643) (lf 6862999522521609830416) (lf 1098993765584797778) (lf 102816082665643)) (node (lf 178126521466949) (lf 9297996782744185028662) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353243) (lf 909820594022334506) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 7748515297854340235284) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 110511187435657) (lf 3227913) (lf 7748380193164053757978) (lf 110511187435657)) (node (lf 130304007577771) (lf 8855419019271705673744) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 8043699252721969889338) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070879) (lf 141299190399026) (lf 14967070879) (lf 14967070879))) (node (node (lf 9346855575561) (lf 3178821) (lf 9224173768856100552742) (lf 9346855575561)) (node (lf 3959873587) (lf 9298140883638609985564) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 981901275455766612) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 141303619682408) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959660571) (lf 3277179) (lf 945849387216158762) (lf 3959660571)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 945844441829752844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846348531) (lf 7305793435686459179020) (lf 16846348531) (lf 16846348531))) (node (node (lf 270365) (lf 116561319805012) (lf 1071964470836527172) (lf 270365)) (node (lf 4228309023) (lf 9150422825756193669166) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 909815645750247450) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 8781596013080202592270) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 13624500363) (lf 3408153) (lf 8781451904489196240922) (lf 13624500363)) (node (lf 61027123585067) (lf 837753102030815256) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 1157554859760517188) (lf 1826977) (lf 1826977))) (node (node (lf 6493974569610265067656) (lf 3244363) (lf 7748542329347709157414) (lf 6493974569610265067656)) (node (lf 11363716799950966136852) (lf 7527082316872943042590) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 113813078204559) (lf 1135026961321525338) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639725) (lf 7748299118475156291592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 837756402579759242) (lf 878297594512916496) (lf 9076680887656518287410) (lf 837756402579759242)) (node (lf 103916399648923) (lf 7527082324569524437036) (lf 103916399648923) (lf 103916399648923)) (node (lf 134705007206597) (lf 747686058359308302) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 1098955282677825548) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368103) (lf 7379400270195359711248) (lf 8781596043866528170054) (lf 1368103)) (node (lf 499745) (lf 9298113871936450363438) (lf 499745) (lf 499745)) (node (lf 121510733373595) (lf 765703206922960934) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 693635713455046676) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 112711552868493) (lf 3522847) (lf 9076707896060143026202) (lf 112711552868493)) (node (lf 131404458746023) (lf 8043492070646436053020) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634058123378647646346) (lf 9298140907827865796680) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990851) (lf 1157554859894734918) (lf 1990851) (lf 1990851))) (node (node (lf 46732801187861) (lf 3539291) (lf 8781713119864653971494) (lf 46732801187861)) (node (lf 65424633258023) (lf 8043708244528061857822) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436465169) (lf 1157509775756574728) (lf 5436465169) (lf 5436465169)) (node (lf 7584211023) (lf 891787499989942280) (lf 7584211023) (lf 7584211023))) (node (node (lf 103914386186389) (lf 927848736225869854) (lf 945853785262669874) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 918828890439909420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384979) (lf 1157559254183215118) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 7305658328797149446158) (lf 2023543) (lf 2023543))) (node (node (lf 11342766217) (lf 7527046280379342618640) (lf 8781596046065551425610) (lf 11342766217)) (node (lf 2105521) (lf 7527172400960118521908) (lf 2105521) (lf 2105521)) (node (lf 9224371956382669815962) (lf 1157555957258895398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 7748398204264028389396) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 87420906365067) (lf 3522863) (lf 7305676356389798494246) (lf 87420906365067)) (node (lf 3288670225) (lf 7527109337371195686940) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 974887) (lf 1157560357721391178) (lf 974887) (lf 974887))) (node (node (lf 14362787998) (lf 3457393) (lf 7305793452179133595690) (lf 14362787998)) (node (lf 135802505322663) (lf 9297942731852075089960) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174948497) (lf 1157562552315494408) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 7748380185467472363532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52231030431771) (lf 927851487487967304) (lf 9224480020227832070194) (lf 52231030431771)) (node (lf 12685107373) (lf 1116987274044571692) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 1071945231933227028) (lf 8120901719) (lf 8120901719)) (node (lf 135805928128694) (lf 8781451897892126474254) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 129204227498123) (lf 7527109330774125920272) (lf 9076861049233799479378) (lf 129204227498123)) (node (lf 954875284611965122) (lf 927841587252805686) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832803997) (lf 141298653528106) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 7748524305053594992660) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 109961364504713) (lf 3244301) (lf 9076545766473557393434) (lf 109961364504713)) (node (lf 103915460059277) (lf 1080943083862753296) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754527527676485861384) (lf 8043708259921224646714) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778333) (lf 1157555958064201778) (lf 778333) (lf 778333))) (node (node (lf 44531361898505) (lf 3293509) (lf 882796793409601574) (lf 44531361898505)) (node (lf 133603213615283) (lf 1116978477951549468) (lf 133603213615283) (lf 133603213615283)) (node (lf 43435743043599) (lf 9298276022413756923988) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 1071986464491683948) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6107160603) (lf 3416479) (lf 1107978974741200938) (lf 6107160603)) (node (lf 16711622825) (lf 981877086199955496) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 1157554856002420748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 7748524300655548481548) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319069) (lf 1117024662070427760) (lf 9076861041537218084932) (lf 1319069)) (node (lf 8523341855) (lf 8855337970971087274030) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 88521021653018) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067229403) (lf 1071934784022577166) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 42333143965709) (lf 3522841) (lf 7748515301152875118618) (lf 42333143965709)) (node (lf 97318524510375) (lf 954846692342661144) (lf 97318524510375) (lf 97318524510375)) (node (lf 181425459019851) (lf 8855355999663247949896) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810593) (lf 1107993271278157892) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252833928) (lf 3391821) (lf 9224281855247157641254) (lf 7674638256168252833928)) (node (lf 134702859460787) (lf 8043618172535514284062) (lf 134702859460787) (lf 134702859460787)) (node (lf 122609439662223) (lf 1135043453995942008) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091597) (lf 7748380183268449107976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 981886983952621706) (lf 981891930814890000) (lf 891810589734125618) (lf 981886983952621706)) (node (lf 138001394393243) (lf 8043618180232095678508) (lf 138001394393243) (lf 138001394393243)) (node (lf 9003002018649834406084) (lf 882794047180668942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 6124985643284297842702) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100067236446375) (lf 702640715162943504) (lf 1062958370959196230) (lf 100067236446375)) (node (lf 1564857) (lf 8855419035764380090414) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 1157532867514368038) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366109) (lf 6567788569145960087572) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 918828891648401546) (lf 3522857) (lf 9002956948562189631514) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 7379472334386467536924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 9298276015816687157320) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941733) (lf 1107994370789785670) (lf 1941733) (lf 1941733))) (node (node (lf 117110136348821) (lf 3440993) (lf 9076870032243798425638) (lf 117110136348821)) (node (lf 101717107957927) (lf 8855419026968287068190) (lf 101717107957927) (lf 101717107957927)) (node (lf 7583965257) (lf 1157532865501102088) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 9076743914961557405704) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 121508719730843) (lf 954870334661230632) (lf 9076743938051301589042) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 927836089694666796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976631495) (lf 725164212334313492) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 8707610878401625505806) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416524425) (lf 9297933711458680799248) (lf 1071967769371410506) (lf 12416524425)) (node (lf 1630403) (lf 918833288486420532) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 1125991177113255974) (lf 6241820749) (lf 6241820749)) (node (lf 69827243728991) (lf 7305712375291212873748) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 113810124972175) (lf 3359031) (lf 8781415882289246978086) (lf 113810124972175)) (node (lf 11879702697) (lf 8043681221830785957916) (lf 11879702697) (lf 11879702697)) (node (lf 114912724033677) (lf 1080976069211586636) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032777) (lf 141301337882706) (lf 8121032777) (lf 8121032777))) (node (node (lf 10330573028833030774792) (lf 3178869) (lf 9076680883258471776298) (lf 10330573028833030774792)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 6107603027) (lf 725164211797442572) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279994892218925104) (lf 6567806579146423091212) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86441664369572614550798350) (lf 109964250038344) (lf 8781541999571487998020) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 9297969756748374245422) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 1157560354097512468) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 7305793436785970806798) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1053937981860438154) (lf 9297996761853464100880) (lf 1099008059235991656) (lf 1053937981860438154)) (node (lf 1630279) (lf 981884782781349942) (lf 1630279) (lf 1630279)) (node (lf 9298154428528259072156) (lf 1107978977626996778) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p40233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19343fd87f905a21d329a0c35717e14cfe08d933d8f2e36d299bd337019a1a34348864d00761a843fd8c070ffa300c3fc8c09079a0f141158b39036a09d41b88211058221c41ab880b17e2211c99c872717f2037406f8a3114ea066499dc5e902a54ce67588dfd065a388299bc64d00761a843fd8c070ffa300c3fc8c090fde190c31e822b16721b4413a83710422121c438854910162fe449187270bc21f2a5c7c7fd1806191c31a83d7078a1b4c13184cb171e1b7c5fb532b879a18f41ec816f14ea34946bd8143265636b299ac02f00054cb6692896f0c8e18f41ec83d7079a4cac6d6816d14ea000c0178d57260202ec55e89f3022600f40338bf1167207bc5c7532b92de000c692932d005a4cac999c1d703894cc6116932f8066000a996cdd907ae0f14019802d1bfa355c12e8233171d4cae6ab864707b20f5c67880bd012e27ca989c71d26254ca638f835105554c9e32782aaa64b37e475082351ba54956331871524a94c8e016813ea6431ff43fc868b0d8d4c7e1ab813ea63b1ff498dc6930dd54c661a88136a62f060c09c53159d4e37e43fd83cd078a36941ad833117da30bc3ae8c2aa4a3118492848139222204a989c7f90f52172440153118aca4c0a987c02d00054c363fe87f90d221b1a985c5f1025a05b2984c3a502620642300c5dd0c024b42983d30706d20d94532530794ba0dc453d53058fea15dc300862ca6070f7c20552d1a5a2054a96dc63525b54c061e28635032104ae0958002a5ff009c02f52fd8c5a1fa415988daa5f7067c1bc83a107b54be656485cea5ef1c4432c52f584fa08b2979c02700054bc62c685429a1f0f74273861525d64b7c32584410b1a0ff2386c7fd09e61c32686cd0d1a1e0f6a977c3f10be61232976c7fd0e194bae2f585ed07f94ba622084c6a5cf1a5c37652e591160eea96fc4e725be192a564c50b0a1a1c742e94ab1959201ac0348ab095932b240338b9ca5c70f741fd436386c60eea970c70f0ee14b7e21184c6a5bb0f7c00152db898e133434a86eca5b31c6c15452d7804e016a96ac80f11c94b463168843123e237227ec5d909f924a648f886e89fb180427e4293871a0a4a2bac19f0bf601640b644fd8aea13f4316851d11ba230648f88cc911318c426348738bca1aa4108846b10e6238c460436391120ace495892885270d8c17f829307764b4415952d3923e21ea968c87b123e222a967c32f21c94b361a2871f05d20a92965c68d0d9d4b261a282e9258f1c7c15552c58d1a1b2a961c153056e2114485887ca5831c5c32c52bf8d36196295ec65f0cca122a95dc3f108694ae63468658a56f203444852b584ae1bca6b1cd611ac60f6a959cde51bc60f6a958cdb71b720f6a957c2c703aa06ca94ac3dd25294ab616080e0a55710ec92781eaa5530ba41ed52a78e3e1962413c827122622d248cc8d912314a9634b8658a5470f8434e8458a5431a6c1a782028fdb1a4c32c460d8fe218343f6529f8fe21fb294ec7f30bd20eec0a9888b2537247c42152998fee1bf494bc3bb11ee23e44475285a50a22ca94ac52d0a1d4a4e48f88f2922b241448a52918052086c02d528f8cc61962946c71b0cb1230e478892b11854a2e43088e79222239a944d24f08794a1e43092858ffe239c35752838ffe239c355526b85a206d2931c7fd0ff2324c36e8c8a960708d411d8d3a9603191c1ec83d700ae02ea57ec7fd0ff62c0c57e86831601489e38c9262900706dc3fe87f907ae0f14913869324d61c7c3d487ab0b320c8c1a786eb0dda125c117825d098212ec40186791bd9200e0f68869100622ec21f86791c8d4a0611981ec90d7040c0714805900a21aa93ec86b07d620144505271887e49be92781eca4d749bc38b926324d549be9138693036e1ff43fc863d0c6a0f641e983cd078a0bf4938864f0dd61bb43d487ab06aa094c0c8927d1b1a49bc93d85cea4ff244c413527d8c6a0f141ec8191243e49ee32386350b8a131c93bc56501ed49c693892270d261fe493b87a90e3a487a93bd27124ee171490f5279881a10441fc8e40a4ef489c349863d0c6a173c1f192758e3a1962939c0c71b2949c633b8e24a4df17140648e12916f241445b526ba4d636740638e12a4d7032c9355227a44e19cc6d480c91d09499e3fe87f924cd49b60648da8918b4904462526b81923632934c7fd0ff249a2465c8d91195232647788c8a4d30874364526788ea1b1a90fc0cb243d499675785151c81489e38e9226a4c71fec91b52619b52031c70f525f9222206a92ec7fb0ff214bc3a5487991de21e292dc0ab24b3009404752578ece2f3292ac7fb0ff20b0c3a65239a49a10fa91ac7fd0ff248e491a525388be494621e9243a4860faa927c869249b236445d524b8cda3a52913c6730cf2489c91f8e5aa493117c923c43d248b0fbc921c8b32483244444b523f8ff6158c3b7523d8c8e18d42b2840b01ee132c91dc085000548e63fe87f90d4e1aa45e352378ace1dba91acb330d462cc2919c65524630094001522f88be0fba452c913114921964828864a45b36a473785a31d0948ae32a86532453159428852278cee19cc75552258d4e1aa4657485992262162911c7fd049a1bb2910cdf7046a3a5290fc0c71b39487674282351b95486e065921985f6372a90bc4df04f21a1c37e52158c8e190c909c4050855) (ReplayFast.packedGroup 6 0x4d6a5e9c62b12de191c31e8bd326b52ffe4b7800297a71fe460483f117f21fec603872707e61ff460188f3000a1a9459c862b12de0f5c1e983cd03c206940e387551d2e1bdc754824d268208b2479c62b0ff6301c3fe8c030ff23024323864311e61a1457d8bff19d610d435286a30cca2ce45fa81a507e22f4c3aa872919e12ffe3fe8c030ff6301c479868515f62ffc996801b003228c44f981990b06138c9958bf526ba4cc63fe8c030ff23024351862b12de18f41ec83d7079a347c01f804114ea2ce4998816ca6571ff460187fb180e23cc3428afb003227cc00d8a31265a2ffc315896f0c8e18f41ec83cd26be125424883f107e64d849958b39007a29d49b2c16d26c700d4001532b8ffa300c3fd8c070d0a2bec3fc932b034a1d529b0c7f918121fec6038bf90e4e18ac3fe8c031a3e34943528755034a2ce29afc7fd1806138c3fd8c070b0606649aec03b26ab02a44168809107203fa5c7c04f000523ce31587fd18061fe4604896f0c8e18f499b86a317ea4d544798b8f26b7122c24a93598056000a9aac7fd18061fe460486a516721fec603830b060e2bec0d28bd2a683014400148f399ce1fec6038bf90af61fe460487270fde1e1c486880b10ba2424404882d0ffa300c99b86a317ea1a9459c862b0c8e18f45ff88f3092a0fcc74b81d10eaa069457d48f38076015c4f9819b11e54cde3158e9091470fb492088a2a65b0c2c1868afb003628c25ffc27904f62bec00c89f2971f18ac3fe8c030ff230241f88bf50d463a42479c4e3015118ae32f9337171e1a843fd8c070ffa300c3fc8c090fde190c31e86c90d8e18ac5ff86250c5215ec2bf858317f22fcc51883f10a7e150439280db14ea0dcc3e5891d0206201c9a688f313e609ec37f4bff8c561ff43fc8b8f0d8e1a843fd8c0718121fbc321863d0c6a4cb406693410e4a1c9c3948bf917a614fc06e80df08ea28c453a81990bd20dcc9aa8807108624740a787c9021e173c5ff85a526af169c73253558ff6301c1868199269f20dc07e5341a65a033499b86a10ff6301c3fe8c030ff230243f7864707b20f5c9a08a75032e17a41b98bfb0f960ee4185830d123a249457d8a31100e203447988490dfe054c26f84e300762fcc4f9801b017d4d0699680cd0ffa1fe45c786c70d924cdc35087fb180e300c3f793410f0e241c484890f100e2024406891d11ea20f49a78a3103320404002934d13e64d4613d84e30dfd4d3e3fc8c090fde036c06c8bf917a617849a1c36d0f954d061868307146203645e9532d8c561ff43fc8b8f0d8e1b2431e83d9079a4cb49a08a7500b205ba9a0d3370d421fec60387fd18061fe460487ef0c860f641e985e906e61f2c5fd891d07720c2c186880715f628c4479810d0dfe006c26f8bf2a65b1fec60387f91812190c31e87250e4e150c5fc4bfb86e617a43c387cb120e230648f891c8c571ff43fc8b8f0d8e1b2499b86a10ff6301c6018c090fde18f41ec83cd265a2bec18582790c5603344608bfb0f0e241c48488071012247447a86ff0c4e138c3e589f306e6015c9a14bfb8ffa1fe45c786c70ff6301c32386430aee15ec2bf8bfb17f22fcc1f885650855230631580cd171e1fe43fd8c07181225bc1e983cd0e4a1ca45e9934105a518ae3fd8c07265a2bec18584fb0ffa1fe45c786c70d924cdc60487ef0c860f641e988c117f24d3c9a887870e522f4c3158ce7269a27cc0038a3126a70374086534d8c8e0f641eb934c8c571ff460182790ff6301c18593370d421fbc00281d110b62174404880b11ea20ec37f862b09be138c0808bf313e6005c51853518fde1fe460487fb180e4cdc27d932d15f60c2c4608bf9171e25bc2bb8bfb0a0a19629a7c7fd180609e43fd8c0706161fe45c786c70d924cdc35087ef0c8e0f641eb8909121a202440588f510ba1bfc0e884e3000a27cc9a6c057017d2306393857b0bc21e1c28f88c1120d4d2646c889ea6831c8432c532d8ffa1fe45c786c90ff6301c604896f079a0f149a486590e421c740d28bd30e524cb499c9340a65b2e3c3fe87f90d92088499653498e2619629a3c90b12414cae3fc8c090ff6301c5fc87270ffa300c3418bf30d0a2bec00d81a501ca4caa9a1c16f14e94cde3fd8c070ffa19ec60152339d3a399c2d08e7e971f4d0c329868d0d1e1a2c348896f07a60f341e2934924661c9416982ab06b64cdc74a930f171d4cde3fc8c090ff6301c919872717f21c9499b93490d1e19343fe8c030c8e1a143418afb268e2fca9a5cd7f0ef235ca9a3c1a525de1b42919d3470d1e1a4435087fd18061fe460487ef007608ac59c827506e208444378871100e202c47989230f96189c37d9233171d4d1e9a493430d1a1a3c34886530c9a1a843fd8c070ffa300c3fc8c090fde191c31e83d9079a05bc53a85e906e61f2c48e880711e64cac92a874b268e4bbc3688bf5034a136c57d82790d0a1bfa9a4d3430ca619343fd8c070ff230245e9874d0e524cdc99553438c9a1a843fd8c070ff230243f780cd26862f4c0da872906da0c1c35c82b717ea21f42f2880912421f2a9a1d343266e1a3434786910c9a1fec60387fd18061fe46048647079a0f14160835717e24ce43938bf9268e4bbc36881a515f61a149a25347878a0f341ab8bf10ff6301c3fe8c0317e61a0c9a2ce171bee0cb474e53438ca6)) (q (ReplayFast.packedGroup 6 0x2e9c51e86932662196251ec3d7078a48c413142378ff6320c3fe8c7f06da2c4c342822f046e1a4c74a82350386373a11bc22f0ff6320c3fe8c7f06da2c4c3428cc50dfe09e41858b390076261c3fc8c8507a60f3432c86ed0e3e3a541698237019a037c94e8a8a90db1fec64187fd18fe0db467546ff8ff6320c3fe8c7f06da2c4c34287f9190a2f7c0d987290cc63a5a1b6cb390076261c3fd8c830ff232143fe8c7f0fde21b4622857f09be1a0c37f8b57034a069c5ef83f90e520db41838787120e201c43d82b7019a3a5c507c7fb0ff2190c31e874d0e9e1c4c2a046ff84ea1a941b882110dfe4a4c437486d967200ec3fc8c850ffa31fc43680050032283c0cd827b09c602a4415880710de28f45ef81a516ae1a941b88210947b21b400d8a3d0032283c3fd8c830ff232143948bf290db2ce44c387fb19061fe4642863d07b20f3443687290e4e2f7c63781a5198e037c961d2f302d5331e32383d907ae018c0308025017921b659c803b0ff6320c3fc8c850c8e190c1ec83d707a64b4c50780bd004a21b454580610bd20dcc0d28bdf060e2b5406680d326992b560cb92c290db191c1eb83d9017a019459c803b10b61fe464287fd18fe1fbc31e83cd00a62d5c13a86a506e2331c75182110cc621b443881b51022202c168884d124605ac3e5810f0c3e05ec0c18ad4a5a72ce442d87f9190a1ff463f863d07b20f3404a92d3034a2d5c031805f0d4a009c75182d102d54b4e3fe8c7f09c609ec0cd8b3900761fec64187f9190a1fbc32183d907a62f7c1b6830717e628f408680cd056e21ec43e8807101220ac4458845014a0eec969933b15154b4e03287fb0ff20f640aa80db26021d3c56a81731b592fce59c863d07b20f345f980cd01a62a2c0b58027130e000a5f9c7fb1906160c18387f9190a0db40cd82b710f6201c9a74b3990b61fec64187f9190a1ff463f86430c7a0f641eb83d3079a2fcc3418685188a2c4c9a98a0f1672066c9ad822d034a069c5ef836d26ba05bc54592d303c2043451e922301a635e437b8d74a5a70c1c002801b147a160c0698101056e4b4c41b535d8ff6320c18387f9190a0db43fe8c7f0d0a2c4c3418c4510b6261c06682b710f6201c41b935d000a006c51e935f8b0604029aec6470c860f5c1e9843503c20ff429e8ea30dee3aa4911c69724454d6e59c87fb19061ff463f8bf30d0631143428b1326a6283c42d87f9190a18f41ec83cd16ae1a9468f8ea3007a198c545926b02dd2ce63fd8c830ffa31fc5f98683188a1a145899353141e216c3fc8c850c7a0f641e687290e4e2f7c63781a516ae2ce454580df02dd4d4e32383d907ae006405f534d821a28f299bcdd305fa307616b862a97e7216c3fd8c830ff232143fe8c7f1d221a945ab8bf30cc606ac74b872917bd2fce1e6885b07ae1ff463f87f9190a3a443528b57045a2fcc74b87b71d3a3074998c71d0e3e31ae73f80cb1c2d307634d87f90f560d3c1a98e17018e36825f9c7f90ff6495470b8bf30e9a0b44601c0c31ae52fce92a8e170e26032c73f48f58aee1e1a42dc7fb19061ff463f87f9079a0f143668bf310b6196c363930d0d1a069492a8b1306ae1a149a28c1c90b74cc43fd8c830ff232143938c6f17e61ff436686a118fe1fbc1eb83c5034a08740d58b130d8e4c8418582790d0a1a346fb8cc51d2a3a743dc8c03000a074442d8809111a23d41dd86ff046e13542718ba718d6283c04082629807300c5f987fd0ff21b343fd8c8318fe069458986850c8e190c1ec83d707a602fc6738a0f000e4d4c51e533197e61fe43fe86cd0ff6320c63f81a519d72c4c603c6851d2d2fce60187f90ffa1b344c387fb1906321432383d907ae2f7c5ff87291a4a087432f86c7264206cc346868f1d622fcc60381d7017e33c45078ce3812e4c3c6ab4c079d5237f41eb83c504be376411a8ba698071fe43fe822b0d992ffe3fe87fb0ff2196c3a686530d8d2fe6421891f106d2fde40588f697eb01240014bf38f221fe4642863d0c6a0f341e2835b0ba61b4660e879718f11b36368864d0d992f4e32383d907ae0f3400181a50042012405d802f04592ce60a082050d4a00f40318d1e95f7338c66f841119cd1d563c3841f121a23e4456474f8eaa193c3a74abd84561b224b7c029000523ce407885e8c571ff460187f9181218ac3fd8c0711e62fcc3418e910d462fd43528b3912de4d043fe8c030ff6301c4798bf30d061fe4604862b1d221a8c5fa86a5167225bc323863d07ae0f341168491006e000a53ac6a51d2127ce33083fc91e7191c47980050c8627cc2194a31a46202f24f9ca7514622fd447980050c8e0f641eb80bf266227ca53acbff0ffa300c3fc8c0914622fd435188f3000a18ac32383d907ae009c0129301017a354455e89f300d22fdc20280f6946323cc00286470c864aec3fe8c030ff6301c53a8afb0d0a0c2c47980050c561fe4604896f0fde191c321863d07b20f4c5fc87270af617843c38907100e23345e986a516724d344f9800714620434066852107ca4d6a5e9c7fb180e1ff46018a7515f61a1499b4a7591e60014315896f0ff61fe432386430c7a0f641e983cd17a633ac751843507e20fcc5fc875505a235d40868a3101aa29d45c7816ea65b3a04995c0cb1c3533ae31587fb180e1fe4604896f0c8e18f43938bf907e2) (q (ReplayFast.packedGroup 6 0x105471a41278ff61fe432386430c6a144c9b5812704ea1c9c24d842d09fa196c3a7874b10361c3c38981a50ae20edc7298e3519ce3a6c73f84130aa2314a27ec6430c8e10b46788e3d1cba104c4bf87fd0ff2197c00184fd058215d436481a5076e3a5a2bac3cd078a15d224dc2750e4e049c9b585130c8e190c215849b1d2e268e3358e5c8aeb1a4434683572672305227ec6470c7a0f3407381b500b213f42ba449b8c8e18f4601881b0206007c58080ab0935206e3fe87fb0ff2196c3a586530d910ede3fe83b70d0631fa1dbc7fd161e31721b6c68506d909d6093827526d60edc3fd89a30a26191c31e849b891a18f41ec83cd26ca038a1dbc7fb13464dac5c7851301c509d61db87fb1346049c9b585e1019a191c31e83d909362a7c1b9800304ea2bbc081881b091a014402592d7004a4c0227ec035091909d63fd86470c7a0f641eb8c61000a09d4246803509fa11140188d35192202ec0348a2084eb1fec3fe8cbb00760144025815316ee2884423827509c602a4665c80b105d31863fd87fd19761fbc32386430c7a18d42168c610af2137c40d848d0076009496884c70c1e324240dc7fb0c86191c2168c61006a13f46c88d950826335a311c80f11ad13f608787fb07b211240188cb526020454577449b8ff6268c323863d07b20f34001804f091a00d40b643b78ff6065c0cc8a9f14962e9c06c8ccb0e5a2fa2093d36b0a261fec32383d907ae0f7432e848707f60edc09381990336292c5108017017d049e1db87fb024e15f452583dd0a2619741fd86470c86040c219449992562132093c7fb076e1ff465d936b08ea0f941ee85e10fde191c31a8499024e13f424d862c89fb4dac1ee83e508ea0edc24c84870c7a0f641e68623103605b427e481b8ff6191c31a881b196a32a4577860f192248ee98784c6995304cc001481b8ff6191c31a86030c0e3244577923b098d13f62f080cd0ff61fbc31e863509fa32d42e785d309f61e4428e87c90b374d1c46744fd8a2603343fd87ef09fa181c6548aef01d6038a24dc4d509c6324451084c700f6000a093c5e1019a1fec3f7863d0c6a236c46e88df1022201c404884d1086233448e88390a4214743e4872d09f61e445f485cd196a1e5c2d285a10b3630e40a78d99153e049c06c8aef149605f41d880fc89331fec1e6837306d20dc454f8c3916ee04ac2ba43b78a264dac243847507ca116c2f080cd0ff61fe43f787270af6148446688cf100e202446e89210f960edc1b98371269a1fbc72e8e731a4a126421d88b30ffe206c02344998932126c316536b8a264dac9b7c3dd26d94dae32f8b130ff21ff411b87fb0c8e18d436393210d1e13149b7872719224dac7158e3b093a38ba9b7c6470c6a13143218e5d1c7a3aa473983e7093a10ac624536d8cba0ff29b5c7fb0c8e190c1f283e7085631829b4c66b1cad4d3e3fc934ea6cf04045fc8152a6c31ff43fc8af10d462baa9adc3d9038e03c4041935aa6bb0f6498180f3010a4d6e092930096271fe4589934f8ff64d36168874e98071fec3fc86510cae1d2a589c2370ffa1fe42978b130ca219544d089a525261b1c351932c96274cc44f98c0316261ce499dc1d718dd2fce3fd8bf2a66f0bbc1534b13a4aa2c4c4f98c03046e1ff43fc863d07b20f3466f93310c9e194c38787390d8e311451e810301e20384001804d024a05b2998c7fb0ff20b44331874ca62b000c93cc0272601337e3fd83d3078a0bf43878bf38ade1dba589c9f30c8e190c2158b129673040c07a4b138a5e27cc60182370ff61fe4321863507a60f145f982d10cc64954637874d03ae1c3c17e8571162631143158b391d3649e47304b398ffa1fec59c49f387ba27ca601c2371806337c5458bf30c86191c21687fb0ff20b44331874f0e9a14bc3878b1295172bec20b8a8a962718d432185711626314c969ce571d0215447524cdf9806190c323842d046e337c7158e35082a2c4c5f98e3696271ff43fc8c630d46317251ec7fd0ff228f45898cbca53b00dc11652938ff61fe438a82c50e9933ae0658e30988b386c75283d3078a4cda601c2370c8e190c21a8bf318063114641c2d118dd31fe3448b2498df198c0d94c4587ae0f341e98ba707be1c9406687fb0ff218f431a81e105a2198c0da874f00061d34204852f0e1e1c44076862b038e07c411692f30076174462285e518de1a8c7408ea51d4e36942d2931498df1ff43fd8cbb153a2f94181837315a931163fd87f9197e2fac65b8aa106060dac2ee8ad498070f7c31e83d907ae0f341688663036a000c070804d045a00cc0b64bf385a22ffa5efce4108be39da587c685161d2e9e3fd87f901b603643a7400b8016339a5abc7f90ff632fc3fe8cbd0c8e190c21a8c630d0600246734b3996721a8c65d876119492ce63fd87f9197e1d846554b138d4e2de251ec7fd14792a2e2098e5294eb0c345fd400d8ffa1fec65d8a47164a3174344800d19cd28f635186a916e527ce29e89f290db0bec3ba485b9ce6168475847c1a66a02ea37fc80f10650db60038ce6846f216c3fd8c830ff232143fe8c7f06da2c4c342823714ea2d5a11bc6ff046e0b4492a87fb19061ff463f836d16261a146018e16846f1bfc0d58b3904361fec64187fd18fe0db4589868510b6261c3fc8c8510da1c9c6378df71d221edc3e08e9d046e) (ReplayFast.packedGroup 6 0x274592801b199d028e3fe87fb197620dc1b88a47060e1fe465e8729055a241c415819704e226843f7864307b20f4c3c3841b019a035c0868c9d000a000c2cf880d143e21f469280a3015121f613887fd09ba138411b8c5d07e23182051c0050ffa0f5c1e2827704e609b45928b731792006c0f88c5d09c24cec051806504b9203600a8017076d167e1ec87fd0ff632ec41b8371148e106c18387f9197a1ca43f789070f06222c4278373032e09c432383d70286202465280eb01da2bac315839702f20eec03280990b3d202646e884f0ff21ff465e85e9032e09c43fd8cbb0fde191c1ec83d70ec218ac0748aeb0c1618b40bd80650136167e05d8a1e88371fec3fe8cbb060e1fe465e87290fde241c3c18787106e0dc452382ad11ba20342cf8d7b0ff21fec3a783d907a6190c08680050eae237445487fd197a17a40cb8cbb0fde18d440483e50cc214ac6b8887d07e231741db8015143e1384316841b0a9e0ffc2b88ca490fb1ff44d0823707f200fc00b8a1e9013198c507459f901a1fec3fe8cbb060e1fe465e8729055a0dcc2f48197028209c44d087ef0c8e18f431a83d907ae040c05f8a1f007e08dc56a8c5d09c218b40738003056e318443e852d10122114490814f0f8e043c2cf937295ab191c321843507e2039a406c7fb0ffa32ec18387f9197a1ca41b985e915a90dc618381970b06034c07e42718ff21ff465e87fb197600ec4068a470332160c186827117ca4ddc31e83d9079a0dc463f816a86e31ff44d0837098ff1ff44d092f286e3000c3fc87fd197a1fec65d827117ca1ca4026804f16e61b3411b8b1318fd0b6608a933c84e31ff41e683710c7a0f644d0827126e234d4001802702d62a7401580290e4a4de4575803b05b20bbc3154d95822630d269ac3710ffa268469a80030ffa18f41ec83cd00520094013802b02d6365454e4d3586e21ff44d0863d07b20f340019231004e00ac0b58d3515394e066d087791b614d2e9a58d7a911b1fec178871b0ee10dc616082718ffa0dc41388b2526e206dc3fd87fd19762034523830d0b0606644d0888d143e001c13b80ff039b07349bfc83b11f22172446c64707b20f5c5184271911a0dc4406801d04e219841b887fd13424dfa446c371111a1ff440689a10c8e190c21a801d04e2198c9bfcbf503614d9e0cc936684e31ff41b88b2507a60f3413882d2911b2034011800c84e303343fe937915d61fec65d880d148e0c342c181990ff232f44d087ef079a0f1407e8003107200a4013880906aa223461a836907220eec13b8271143e01245b943718ffa4de440681a516e60dc407852e18ff64b829bec7fb0ff214ac389874a86e31fe43fe8cbd06e24de457593710ff632ec4068a47061a066401d89a10fde0f341e281bd17920e6c13483bb1116201c437820b03c6079461a92f306a94dee1dd80ff111a242c41c5379a4f21ff44d08002a6ef2a742f480d309fa2fe407e527987b2009493c53718ffa26849b88002a6eb0cbc61a53738f22174465853718ffa1fe41ec83d7078a00a4012802726e209749808bc915d6019c50f804b009208dc3668a3d1bf24d1c6e953718ff21ff465e863d0c6a0f341e28029004a009c0158d3910060d6c2e98d5d26d730d49b2c79719614b9e3fe92e6a68f1ff41eb83c500ca08cc12e8bc8a6871ff432392db0de14ce60cc81010152335e41c890b1059204664e80df17c9203601d87fd0ff232f44d087fb19761fbc323863d07b2000c4088029004a009c0158cd7019a4c0454e8aeb032e17a41b984fd108a2124404880d119e249496882d91b2a1f2c3158b130d4203b42458ca507ca14f42bb852119394b463fc87fd197a1fec65d87270e52327406e8be4902300ec3fe89a10c7a18d41ec83d707a60f341e2800300520094013802b19ae4c0454e8aeb1a6a0b6431580ed194a182c4088115022632c461a85d306aa200c3d382ef04ba34e49588bc90dda488611c8dd690231fe43fe8cbd06e617a40cb87ef079a0f140a8884110922044406884d124a05f43e383910f220d6c61a42d98ff21ff465e83730bd2065c3f7863d0c6a0e5c16c815110822124408880d109a24940be87c70c0e1e442e98cb085b30e5c3fd87fd19760c0c3fc8cbd06e617a43f7863d0c6a0f341e28115022632c461a85d306aa1e4440182910f8e0b6448d887f925621fa6cac7f90ffa32f41b985e907b24c0457587fb19761fbc31e8635079a0f146d68d57022a044c0b98cb1186a174c1aa879110060a443e38dd912360bbc408862b10fe0c0c16c4d358ffa0f649808aeb0ff232f44d087fb1976190c31e863507a60f3439287270e5232745f2854305a61c8469a80f70a220bbc14d85d3186a200c0898d849a6b1ff41ec930115d6191c31a85030aca32c42638115191a34d46cc849f1b29335e3fc87fd197a1fec65d863d07b20f34013804f009a05ac11b86cd16262dcc06d86a9193a1c9c7514c7f8d523a8a630c7fd0c8e18f41ec83d7079a12342248031006a111465880bb02da4c046468a1f153a2bac03481151a69314e471883c9807104472085511c612e3e9108dce961f37a471d82351b7d2c06018800280171a1c0054afb8ffa09643764aef8d161baa545ce531cce127474a457585f61dc227ec37302a5134e3fe84db09a6323224dc729268509d65458afb1c56)))) (q (q (ReplayFast.packedGroup 6 0x191c1ec83d7079a1f1c3e58a3d045a0ad401f87c1143d0ad63c887f90ffa32f41b985e9032e09c41e683c502a23494087925506b24dd46854277846e24743fc87fd197a0dcc2f4827113421fec65d87ef07ae0f3464e87270af61f2c51e822d056a09dc33283fc856b233442185e9032e13f4233852084ef09c43fe89a107ae0f4c1e683c501aa291c00b8003143e00dc01f8d1508be343203bc09d100e247446687f90ffa32f41b985e904e226843fd8cbb0fde191c31e8c5d0afe01dc64e87270f961a840bc8495046e0f9c51e8e3d0a421d3c0d2827682f319941fd40a38d42191c31e83d7079a00cc01a822d092228f411b4077801a0274403891d10f621bc3fc87fd197a0dcc2f4827113421fec65d87ef07ae0f3403b827703ae028c5f28729060e126c3e382b50d42000c15b802d006605e41168b72856f0a443c887f90ffa32f431e8635079a0f141ac8c350f2e0cbc1968cb11b1200dc2e94277801a09c43fe89a10ff632ec32383d907ae0edc68e814300423684105d30f0175028e03b80cd001a0274403891d10de1fe43fe8cbd06e617a44d087ef035206940eb8b7302f2082c39287cb147a028c11b420b8ffa2684321863d0a920fe4051c0a3000505e63fc87fd197a0dcc138864707b20f5c05d8a1f007a09cc682820b19f6078c9a340a38ff21ff465e83730bd209c43f786470c7a18d41e683c5005e00b401884910d421b243e4868d0ba60d6c9b54077801a0274403887b10861fe43fe8cbd06e617a40cb827113421fec65d864707b20f5c1e683c509fa053c087817917ca028c50f80bb04ee1c9415b82c1000600bc03b83551b2a2baa15bc7fb0c8618f41e983cd05a6150c9a5856705e61dd213bc00d0c8e0f5c1ec82710ffa1fe465e85e9032e0274403884309fa1fec65d837310f605e45f280a3143e02ec48e89a10fde1f2c3508bd30ff21ff465e8373013a201c48e85e90fde1f2c35082711342191c31e8a3d046e2c0424840a38ffa025401e80a316e505e63948307056d028e0d28020801b027440388430ff21ff465e85e9032e09c43fd8cbb0c8e0f641eb80bf143e028c64e83710e4a1ca45f2817909fa00f45b981a50766317400680dd04ed0ece13887fd0c8e0f5c1ec80bf143e1fe465e85e9032e0274403884306e21c943fd8cbb0e522f940bc84fd007e08dc0518c9d0c864aea0bcc7fd0146327432383d707b209c405f8a1f117e210c3fc8cbd0bd2190c31e83d3019a05e40868549148e0f941f88237007e13741d9846a86e31ff404e88070146327432383d707b209c405f8a1f123a210c3fc8cbd06e617a43f7864307a61f1c3e586a106e203340868a4701a62f940bc843507e208dc01f83b3947a333c0d28007164905e63fe83d907a6190c066810d148e034c5f2864707ae09c405f8a1f18ba00340bc81a5007a2dca1b8c7910ffa191c1eb83d904e202fc50f87f9197a0dcc2f481970c7a18d427e814f007e043c11b849507e2317413b853d0a5a174474485a5196109de3fe864707ae0f6413880bf143e190c1e9810d19a6002452340a38ffa191c1eb83d904e202fc50f891d119a210c3fc8cbd06e617a40cb87fb19761fbc31e87270af61f2c35080a309fa148401f83e5092a08da051c7fd0c860f641e980cd01aa028a0bcc7fd0c8e0f5c1ec8271017e287c3fc8cbd06e617a40cb864307a6054c66780cd0012028e0868a46813b1fe43fe8cbd06e6065c13887fb1976191c32183d907ae20dc04e8be50146291c2c1830d01fe03f400280d5017e327450f800700122c9462e81a516e600f421a827307ca0fc411b84dd10e5028e48382710ff61ff465d87ef0c8e0f641eb80a3194a15dc0bc8a1f017e20340818015164a0c2c68e8d730f0a050c40441798ff61ff465d80a3194a15dc04e8be511ba213c3fc8cbd0bd2065c13887ef04ee0dc41d8830b06062c94315817901d2040c575860b0c5a060404f809b199d0dc648387fd013a2f943fd8cbb014632942bb827711ba222c42787f9197a0dcc2f4819704e226843f783cd078a0eec1b892d102061e0c3b0862b01d22bac001860b07360e443168bc9186a0a6c0fc8355021e20240bd809f199d0dc644581970ff21ff465e83730fde09dc1dd88dd02f20f641e98643021a02543fe89a10042000c3fd87fd197615dc3fc8cbd0bd2065c13887ef0c8e18d41b88aeb0c160e6c3168bc909ba135c11b8c8d18c2021c2228425098d0dc63fe863507b203a4315838d072a30d45e48083261105e61ec83d30c86043400287fb0ffa32ec2bb88dd10561fe465e85e9032e26843f7801b18ba13843169305014e182c658806515d632a498040a38ffa02745f2888b0ff232f41b9819704e21fec65d87ef0c8e0f641eb80eb01da2bac3158303072e0eec0bc8103017e028c50f41798ffa02745f2884f032e09c43fd8cbb0c8e190c1ec83d707a6043413b8a1f017620340328d731a3a050c0bc42778ffa028e13b8273164a06945b9409d9116213c41b87f90ffa32f41b9819704e21fec65d87ef0c8e0f641eb830706e2291c05186210aee329407580ed15d618ac1cb83bb0302019405d8a1f013a1ff41d98099030203ac575409d8ffa1fec65d80a30afe31742bb8ca50c4220dc1b88a47060e222c42787f9197a0dcc0cb82710fde03ac0768aeb0c560e5c1dd818104ee) (q (ReplayFast.packedGroup 6 0x8dc5898a3d08d6347c14989be88d7369468f81431ae908363fe87f90cb61a4436441f7801a1fe455089bf14ce4c1c13d86a503ee248c4058871041907de3fc8aa10fde18f431a87cb0f8a176c3c885d31531004e13883d92602004c01b81f303ee11aa2cfc00d0ff630e43428b068af7046c0898ae488d7191c31e9255043a337c248823708d64b84622446b8c7a0f341ec816d001a1fe4351837126c22a840898c3a83ef004c01b86350c8e07c497384cb03e607dc31e83cd07b209c40b683df080e070c269866126fa109432c85cf0e221c5410e83e908d6498400686f70dbe36947538e6b0b4e3222269c6470c7a123458981a7034a283a009c27107be1ff43fc86470c860f5c1e683c5007208b4347865b24ce1b1c222838d04c6004c20381c3037f075c21a401384e218f41e683d902da0f141eb925506aa00e43fe87f9045a1a3c32d86c708921ebc222838d04c60fa466f862b002606e46dc8dd7047234e2009c3cd07ae495413883c506aa08b401c868f0ffa1fe432d86c708921ebc222838d04c618f41ec816d07d2116c933820507be1fec0df874f141e06cc28980e1080e006c07c840d002506fe32383d707b202ec0d281bf13990fa62698a7280272c3c1f4889711321ffc4008861102a15ec581801319dd15ee6f08d851b7211a619881ea837f0f5c1e283cd045a09c401c868f0ffa1fe432d86c7088a0e34131844924aa0d543d782d1034a06fc0e18cde871b1ff437541bf8c56003413d84e3033618f41e683d902da0f5c1e983c504c606fc1c6846909a615ec6c281431ac515ee3fc81b916062c7c5958b0709fb1e5c75644d38ff22f3c5e1933f1735126e08d8db488d333ec6828d071a5a34041198331173509c600687fd0ff61fe4323863d0c6a0f641eb83cd078a028c01a802d006602ec093816f04e208dc26d83b717fe196c36681a50d8e4c8492a86530d1a132c13183570386337c315877108d2066c13d838d007e341468582d71a510e3600687fb0ff22a7c5508a7d14b62a3c539830306d20e3434286df253111a600687fb144227344f686850372373a1dbc3d7079a347c11682b7852626fc02189e0852700fc0208a6684e30f3431e83d9006a00cc093816f0c8e0f5c01680bb0146043c1ef800d0ffa1fec3fc8635078a1244246865b26fa09c497784690d920edc92a874d0e2210242e68357027603ac077801f0c5611ac1498683197e2fa45108a9f149617a41b980d305fe160400482b6852700343f78a07150228ec60a8bdb033609ec069829288d718d431e85cd0c8e0f5c1ec80bb1a3a399c6738d4d1cfe3a7404b85a1143511a61ef86470c6a1a2c2658406876f1ce432d83df0d72196215acdcf1d360b5c70b42718c7a191c248865b091a4df41e683d9024e05bc39283df0ff61fe4321863507a60f143a7881b07f61d2c0d284250e221c5408685cd06ae09c415a8cbf194228845948a4b0bd20dcc2be80d5000e0c2415b42b587b20f4c321810d001a1fe43f784690b060c3415a8a23076e2732234c00d0ff21fbc51f8a2b149a15ec18583b78d0a2fea15ac00d0ff20db458f8b1b16562c1c3cb80d51b0109c600687fb153e296c4df836d144d049e3fd87f90c8e18f4589848d0a7a4d32006c7fd0c8e18f41ec83d7079a2684138800d153a05bc0b682b5076e2e9c5898127000600b463080bb0837109400f4127879a09c431e83d90ffa003454e816f076e2c4c0b687f9197a26843238003014600d463084910a7a049c64e43b7879a09c431e83d90ffa003454e83b702da1fe465e89a1000604ac051930b186a3a8c65887971d620ece34687ae856b0edc13883b3083609c43fe800d153a0f3431e83d902de1fe44d087fb08d21d3c29e82b488d31ff40068a9d079a09c431e83d905a205ba20dc3cd04e218f41ec87fd001a2a740b78b13076e0ece1d98d24876f0f34138863d07b21ff40068a9d02de1fe465e87fb19761c9c394881087671ff432383d707b209c405f8a1f0c7a0f340068a9d02da26846718cf0872b1b3451e8d1e86e336642328d00856f065c0808bf9029d09de0348d5084170c0c1ca83ba813b196c24a4077879a0f1434e869906b5003604e8807123a22fc42187f90ffa32f41b985e904e226843fd8cbb0fde191c321863d0c6a0f641eb800d00ee09dc350865f09361f2c3e48be50e4a1c9c3c88c9d056e08dc363930d26421a3c1b8854907ca10942628c8d09a611a42358439007e32c450f820b0ba50dc63c887f90ffa32f41b985e9032e18f431a83cd078a0334160814f06ae043c61a85d326c90ade3fe87f9197a1fec65d8373013a201c48e85e90fde09dc35087cb0e4e327403b827113420fc415acc61000509de03b800d013a201c46687f90ffa32f42f4827113421fec65d86470c7a0f5c1e68277092a12441f283f10cca3274393857b0a420354523801b00064a740d84277813a201c006807704ee08dc13887fd0ff232f44d087fb1976190c31e83d707a60f3415a87250e522f941b880cd0a860b4c39082b71a3e1edc51e80031a5a08b40fb81f30f550ade13887fd1342191c1ec83d7079a0ada1b8c7fd0ff232f404e8807046e210c2f4819704e2268432383d907ae0f3427e82b7807e010c50f8b7301764cd411642b5813a201c11b891d10861fe43fe8cbd06e617a413889a10fde) (ReplayFast.packedGroup 6 0xf64183816f02d6009c40343b186da2caa183c7f9052626941ec86470c860f5c1e983b1060e043421a8a4d18c62d5c13a8a231462004a183c3b10ff22a840cb87fb197e00343238643000a0c1c186858307721a0c3428c63165610ac00c8013144600ec13d84e326a90ee63fc87fb197e0c1c2c1830d000a20345504307800a0ec43fc8aa1032e0a4c39287fb197e00343f786470c862934183842b002e006c0098a23165600ec13d84e30d0a0c2c05483b9106215944718cab121e23d2183c2930ff200141838aa10e4a1fec65f800d0fde318c341857f0a9e2cac13c830b0f0e243447c885d03a1153e6b987f9149a2fac4d280150006288c2a780c11b41153e3fc80271a3a069401e8b7887731fe4321863d0a82202465143b18ff22a840cb82930e4a1fec65f800d0fde0f9427e878118c6137c341857f1ae639fc40780050eaa107c1d883b906060c2c18688a7115e22ac6048b2b149a24ac471890b002a2134487882d144603b4074877f015232ac57881430a9e05f2407c00d0ff21fec65f8683134a0f64323864307ae0f4c0868ce7149a00245118a31017d202e73385cf1b421e0e2d18cb68f031fe41838beb15420a4c3fd8cbf134a00341ec86470c860f4c3c0810d086629340098783198e0694595836d17ea288a3c1c4fd0cc60a4c3fd87f90c7a18d41f8847719461d2c06a87111ae236046b685cd0b4232da3c0c7f90ff632fc3c0830b061a2cac00d8a4c8f03109400284fd05261c943fc87fb197e00343f78781149a160c407868516560064511827b09c620443c1881b190a0fc465180d51ae2202c6b5481b832e00fc9aa4811801a138c13d87f90ff632fc2c181971212243c48588e3105a20f40548101007e035464283f11945203e3fc87fb197e1e045268583000a20360cb87250fde1e1c48788e3107a03fa3c0c425000a13f40cb86630e4a1fe43fd8cbf001a1fbc00b801b14462cac13d84e30d0a39fc729880b1d361e0438789090e96242c1f8882d190a00fc054480b8ff2190c31a87570aa215c465543078ff22a8433182930e4a1fec65f800d0fde0f6432183d3055a0c1c50783e51016293408680050eaa2034631475589be1a0c2bf8754901b0a4c1ec83d30c86043400d8c6e90171fec3fc8293197e0034069867b1ae520266b98e350a2e39fa149c2930f951ffe2e6844900050a4e3ff866325262c4c3fc89a50c8e18f49a7853d092a123435c80030ff20f6431e8635079a0f1401b8031089200d41aa819102da30ec3d782931541201e3fc8801934a000a3ffcb130ff226949a043af8d3a19620a6c19b00d2183c0528829105e24ac47c884d108e05fc1d7814c80172cac0058c628f97198c93547c58aca03ca1cac7fd0ff20e5411b47c1801a1fe4352803d154115ee1ef842507f113f6330937c89a717a41b987cb029e2494471884888d738940658e8c84e31c3c32c420b8cc21962090c20b153229f40908a58841715ec5628115185d0276330809c83ef34746d081431ae5004e00992dc824f0f7c389922880f7082c03d832f0662379203dce030656389a009c7250c7a0f641eb83cd078a09c40b68013006200bc093807b045a49541aa8739076611ac27e83e9010607dc54c8a7d14b2048410541f7879a0f5c11683c524aa0d5439c83b30cb60a4c6178ac503ee04549be8da109a6167a27ec3cd078a0d5431e83d902da00343fe822f0de213f43e28c250dbe348c3e08da88f8b18f41e683d902da0f141aa84fd0ffa08bc378800d0416046c64486df1a461f060a18d7889fb1ff411786f1001a1fe45508a8f153229f436f84fc88d70f3401783c506aa00c439c83b300ca1fe4042808707d211ac5508a59153229f43cb81211b690ece3fc83b28e731fe431e86350ba6173c346871d0f5511ae1e683c506aa1a843fc846b07660a4a235c1970ff21fbc61d8c2f158a17a41b987cb0c0e0e6c08a892702fe0b664078856852715ec105cd891b6a0cb46c641f7985e2b1408a8d991b3a16846da407b802600c4017812700ca18f41e683d904e205b439283df0ffa1fec3fc86470c6a0f14149864d0ca61d2c22586a10d9a1a3424692ef0ba60d6c9be8407081201ec042808707d207dc16c820b1a2a341c6808d1903ca168c617420b801a1fec3fc87ef0c860f641e9820b021a00f45108a23140e26b4341857f14e90b663fc8b79155e2db416c8b448417065c006826f0ff61fe43f78005003e03b4315846b09c600f40538b7916ee20c41b992b7041511ae00687fb0ff21fbc5108a23140e0c0c341857f17f507de53381f703ca29f2225c02f00620f7c323863d07b20f5c2488237076e28f405f807b1cd6347c2038461084a38da149c031005e049c31e83cd07b205b43238293092208dc1db8a3d08d601ec03c8a73001a0e3475086df151d0a4e3fe87f90f89004e31e83cd07b209c40b687fd0ff2191c1eb83c50176004c1498037076e1124222844b071a098c3e087390f8b196c36447c18c7a0f341ec816d001a1fe43e08aa10d4a299a3e0c3d92602191c1eb80bb001a1fe43e086a514462f3c649803d00d633ea3e0c00d16be2cd45578b6d0dbe04546d4473987ae0f14131864707b202ec6fc8d1f1aa23a8411c89ed14e600f459a43b78ffa1fe411b86cd147a0eda149c64707ae0f6405d863d079a05b401c820d0922))) (q (ReplayFast.packedGroup 6 0x109402a8279000a002c06687ef0c8e18d41eb83c50efa1dec0809339107a20e4471890b11f620b405383b90df61b4c1328bcf0f0208ec11c84cb1ba636e434e841f8cbe49a21dcc03b0ff22694323863d0d42117424a8aa1076300fc64240a38ff2288c0cd8095009a109402a8279000a002c06687fb197e00343f780a30da61bf447b88fd11f2225441d885f03a22cac00d8a4d061a4d7a051c00b0146075c081801c81473a546a687f907ae0f140518dce812b001402683ff0ff21fec65f800d0fde0f5c1e28c6309be1a0c2bf841d115e238c47d8d4d012a288c010827b03ae1bf46e783078da6028e11d8786812b1fe463189a507b2191c1eb80bb01ae028c04a40d7809a1fe44d280d70811025600687f90ff632fc34182930c8618f471a853f012a328a06bc565009902563fc89a507ce0c1c642400b809a0a4c3fc87fb197e269400683d90c8e0f5c0058a23017a02ec04a8c630d063a5c1d880a38cca0c1c1fc409585261fe43fd8cbf001a109400c83b1180e2caa005c04d05261fe43fd8cbf001a0f64321863d079a002c04a816f1542028c21285490762328c74b8d7b1a4a035c342803d17d62cac0d28b7881471fe41e6863d07b2002c04a816f1542001400684e3009a0ffc3fd8cbf134a1fbc63186830afe07dc20e88af0006238c05188fb26a10256002800d09c609ec0cd804d07fe1fe43fd8cbf007602a441988951162025463186830afe107204ac04d05261fe43fd8cbf001a190c31e84250a92328c04a83b11d2e1a14595801b07710ec63fc87fb197e0a4c321863d0a92328c04a83d3079a1464305872b1c6238d45f5877905a63904390923e812b35ec6b3934b0a2a03fc6b8400b809a1fe41ec864307a60434526800b012a334c0038b2b029b0a4c6bd87f90ff632fc321863d07ae0f4c1e6934b03c222341698beb0e56328c2a180ff8e3248fa04ac7f9007603fc63183d907a6190c0868a4d012a0a4c3fd8cbf001a18f42518aa101aa328c2a48627076103fe3fc83d907a6190c0868a4d05261fec65f800d0012107c678860b19a5002e3fc83d907a6190c0868a4d0526003431e83cd02de053455080d501a6328c5f5854901fe00f401f8b79190a06941f8800a81ff0f943fc87fb197e0034667841f000e318c59583f1034a0e52026c64701fe190c219804d0ff2191c1eb83d901fe02f451187fb197e003463186831a9a339c04b8d1c84ef190c216827518c5053667e8cd3012e34c2026c7f9134a0f6431a83c5009a09dc578404d8ff226949ac8629019a1fe40268aa10076003432383d707b203fc05e8a2309c609ec3fe863d0c6a131c6498069029a351c0878115022632dc61d85d31a8612743d386eb1aa91e1623b802b00b918a63fc804d154200ec32383d707b203fc05e8a230ff632fc006864307a60434526862907ca107c2198c62883f160c271827b03361a0c00480a9083e20cc44a88b08c531fe41ec83d30c86043452682930c8e18f4216854918c6328c00480d519a501363fc89a50c522bc402680028c531fe44d283d9262909de9798190809b1fe432383d707b203fc05e8a23001a1ff431a802b009a013c2638b790d9a321464986a704ed128e3fc89a507b218f41e680cd258503fe3fc87fb197e003400280ff0d061a146318b2b04f2006c00c8a4d14460664186858309c6128c9aa46278ff22a8406a80d319462fac1f881a500c5128e3fc800d0ff632fc07f868318c61a1459580191446006c52686470c8610ac13c800507b218f41e6803b03ae128c3698627019a05bc550803d01a62de40d28bea8c4f00ec00684e30ff21fec65f8a4d0b060c340cc8293134a1fbc080883d11c623ec37d845d15421f0401f8b79190a06941f88beb01ca328c3958d7a88bb0f6431e83cd02da028c00141cf8616073a02ac00505261fe43fd8cbf001a0f6432386430c7a0f5c314862709c6136c5118c850176006400b805700aa00ec5958a4d16f22a84185836f26ce035440740ff88ba09e400687f90fde0f6432386430c6a0f5c6a6842b1ca61e1407f86fd09c6135426d8a231926321405d8477098d03fe22e8279000a1fe43fd8cbf11ee23f447c889510be03fc526801b1656074618581d081ff20ec66287f90ff632fc186858301fd09e600687f904f209ec59580191445117600282930ff21fec65f800d0fde318c26f857f08ba29340818e971a9a394c6b9860b083e22bc47188fb0f0a1bf490b827b1656005451147858ff2191c31a86d3094a1334649460b85261fe4321863d07ca146c40644a38c8e18d41eb83c5101111763fc87fb197e1fbc1868c630afe00140cc80ff107a238c48787850eae003426f883f112a22c420e88e5134a0f643238635078a353422e862d0c16128c5788c9303224d8c263460b9a9a1fe432386430c6a183c305860702ea324c6558cb71b42131c2e3857088bb00343fc8c6309be00143fd8cbf0afe066418680ff107e2254458841f01f226941ec864707ae007c00180bb009600ac642845d1ccd203e066880d8a92328a404c4cd04ca1e023c3c265179d1e063fc8c93001a2f3c36f87f919261ff45e786f100d635523bfc8e310611d5613d84e30149153e0cc80fe87731fe452689a507b2190c31e83cd25e605ac55080d5194615042b2800324f203ca183c04b00050a4e1e682930c7a) (q (ReplayFast.packedGroup 6 0x3a3427e8e40900f32e4591868918b520065f6879317dd1f063cc879700151e1e3c18c890f2a321a3c1c7f9183e30943c98c228f031fe411b8c1b0f26305a3bdc45f1b211d160058bc30f2e2e6a39ccb310db62cba37ec6db177d18a65af8647086e18f424887fd16922d6c59786dd0c01189e3c98b428c4710441f5460b9a46082475046019a461194750459d967e1e545b5457fa51207aa24dc49b0aef1b9436f800c89371ff41f486db172a29c43cc849a8a3b36a41988eac89bf2794504806d138d136e26d89cb00da27a226dc06900d62aca251cc7718e61a945a7445d846e1ff43fc8c670db62d243528c68809749e43fe87f9175a2b6464580671426012c0248c670d522d6a225cb9d18921b74623443195622812217c19701aa0c24080441f8e6a1d1432c4419971a495c5dd410b82160392205c42f0c8210c21fdc4e525d10f6627685ed0c950ee63fb86fc876313d405d43958e8e17d43eb436d8ff20c6c39e878a82df067c0b7430b83de4bd2183c3730f910ac632e83f884f318bc319849084ef161c30c84e70c9507de34586f283a305f42d5862310ad054e362936c80ab065c1b7803d02a5013638983e30a5e143a005c00b0ff201340178800809b01343fc800b004a2002026c63d0c8e013402a848d001600c440341318e2e1eaa02ac00b0ff226941ec863d07ae0f346428055045a2de41ca804315424c3c0b64055801a1fe464284db00aa1fec65f87fd07ae0f1435086cd0cbe1b1c990868f0262288c0e8801903ae318c12f8683171e2f3a0e8c04d0ff21fec65f800d16561a140e8413180aa001400580650ff21fec65f800d0fde0f6431e83cd033609ec0538831105e238c47c88fb10764d44341868518c62cac00d81a5149a2fac186858302020334069816f1541015602687f90ff632fc00687fd07b2191c32183d7079a02fc5118055190a04c4116865f086a1b1c631868f0d0607467338e3508c23472098c7f9190a2de4020839480ab191c026800b0ff22694321863d091a015425b8435080d01563fc864704ee01364038055001601943fc87fb197e00341ec86470c8618f41e68025005a00bc0b68aa1032e0134341868518c62cac2198019000a09e400d8a23149a138c1868583014e20bc47c883b02620402026c7f90c7a002c01283cd07b200b40b68aa1009a07dc0e8852d05270b0407341d1801600c4733802d1b421fe431e86351cfe173c3c1414d87ee0fec32e849080ab0f9400587f90ff632fc4d2800d0fde0f6431e8635079a0ffc02a8c6309be1a0c2bf8419198a22ac456890b11f2237c46892310006347401680311b4205b47338aa103ee052c0a1862d0b3a32dc2e784fb0a5a147465140d78496080a02ac00b0ff226941ec863d07ae0f341e280552462000c016802f006205b41aa8c3b00f6035c116844a81af1ce41d94055884a0f4c1eb87f90ff632fc00680550d0a2cac0f0800b0cca26941ec86470c8618f41e69231000602fc016802f02da2a8406b810d029a2934098c0d501a6328c1838bea81af1ff43fc83d7079a0b040da8ad505de08b43638653054d015600584250ff226941ec86470c7a0f5c1e983cd00aa2cac0f080d702620b049188003017e34740168a2302da2a8456a83b082631fe44d28003009b385c00587f9079a0f14016802f0099035e1498e9700161fe44d283d90c860f4c1e68d73021a035c1698e1705622faa06bc2ef000603c4051c083038d0156332800b0ff21fec65f89a5001a0f6432383d7039206cc02a8a4d06da288c91880be80ab002c3fc89a507b2190c1e983cd078a043400182c1005a00bc70b804d86aa36846fb832b1875002e3fc87fb197e269400683d90c8e18f431a83d700aa02f451180a30006002c63186831a9a025c68e80d725e600ac4058e7e801701340e887f9134a002c00180a30c8e0f5c1ec8055017a288c3fd8cbf001a190c1e9843503c2199459581b303621a1406e8d4d07fa025c0288d1c809b07443fc89a50016000c051800d0c8e0f5c1ec8055017a288c271819b019a013414987fb197e1fbc3218635078a10d41dc8405195615dc2058191024a04c40748133154230ec3ba8cb706ce0c2c04b8600881719940e887f9134a002c00180a30c8e0f5c1ec8055017a288c14987fb197e003457880f705f60c2c04b8067179e06f459581b303621a1406e8d1d00a20ff21dcc04d03a21fe432383d707b2015405e8a2305261fec65f89a51926102c075856f15e201a4185cd571a9a1de46ad41d18ff2269400580030146191c1eb83d900aa02f4511804d0c6a0f145268009000e318c59581d116ae0ee42028781037a03c49ad830a8773191c1eb83d9017a18d41e280f326ba0c2e0c8927901c60384019830787e206941db41d18ff2191c1eb83d900aa02f451180a3000e2cac1e981e081470154026829319e21fe43fd8cbf001a0f5c1e98ce70d0a1de45958cf503c215bc43640958d22107a02ac00b019a1fe43fd8cbf001a001404a827900aa006400b8b2b149a1a1418581d10332160c9bf810080ab0254026842500aa09e4002800b019a0a4c3fc87fb197e00343f783d7078a288c0cd80a30d0a2cac00d81d7149a11746ec830d0b06040499c8d57107a0ee447188fb060e1bea22ec7f9012a1fec65f800d01461a14595801b149a075c511819b009a) (ReplayFast.packedGroup 6 0x4cec0eb82cf038607141d383da944f289c5504b29805a2c960c1808a96470ce41544a8f867e2a3a58fc2c903aa31ba58dc6650369289e57b8675144e394c72780cb227e2a7c994890b05be0ba415e83da959313c405e4a8f86960f6a513ca8f0412032c56480c92066031438f82ef144e3eda564c3df11f22b22589c2cd03692c3e2fe838702dd2b2668e8d1b15923c32547c3df0d26032c54780c920661c7c1778659038a06a41534a8f95ee1a4c5478b0f080e1c343754b0f8d26125c25792ed087622f440281e9045e1bb2547c465151d2bf619181ea95ef091c57ac1d30385121624283fc95ab032c7864ac98d261c7c994890b05be0ba432c82bd03520f6c12381c29567025c0224aaf89d22aba488c911080d2abe14692ec93c310ec4f086ac9543032c8b28a3f0192419a54fc0c920952a764108868951f23e451f8f0c950309640e14a7590ca22dc47081e908761ab411789e094e70e143ed4a71881a125c2034a6785de071a52dc2ef032203da52cc71f05de0aaa525c45f148f490c21d4a3f85de4ca251ec02714770f74001420b87ba1c441054a318d260f7c4804a2b86ee08b2513c2c1054d24ae06490128df31be410386ac923f19941fe4913841211943574911892e10ea485c71f06a20aa2482c0c51f8d238e33480cb211a1c7c0628fc705820aa41a888e292031c4494748ff804e055409e48f987be4bca477c4650875238e064901891b31c7c15448bf82aa039a458c6fb0c5b2fdc31647ff8bda1ffa457c3e32479126e2cc849a83a306540e8414d87ba0532269c3e31591065e0cb84d2912b20dc45f47eb806a22c2217c57d085d054e1ee8152860f1fcc1834151832e05420a7c197029d1fa63f887e88fcf1fc43f5419b8fe21f9a054c19b015102960cd80a48203066408040fd833203f23e3c7f30f8d1f0e3f987c28f931fcc3e446fb8fee1bea442c895110921de44a887690972254425488791c622ba42ac8e310a9208e44388229033221c40c482191b22082438c8f910e1233e48588ce9103242c44048d5923e2352469c92b11a523a6477890091c32414474481f920a207a40ac9131029237648888fe8c5b238431648db91ba18b2448c8db0c590eee44883ba911f223c1dd4a2187ba48c20bdc19502f505f60ca817c82ff06540bf40a78336029a0c0c195030120f634c883c87f718541fd43958ff20e521d8c1a307610ac61ee82b086170ddc185475583361d5250fc3dd25d5284e0ce9308941f13b49774a098aee498a05fc1a3017d02e60d180b8816f068c05b40bd834602f20b5c19f02d50fe61ee83f88177068c05d4169833e05a20b3c19f02cd05b60cf816c88ab0f8422a470b8ffa1c2a384c7fd0e111c1e3fe87068e0b1ff438243f787ba0fda1fec3dd07f914361f1850c8a170f8c28543f587ba0fd2204c3df0811101e1ef84068a1f0f8c287445387c2114a22cc3e108b104360d0810c940f1c4c92e445787c2115a502c68f24cd1f6e3fc87da8f1f1fec3c7478d8ff61e323c5c7fb0f151e263fd8788832306740c847d98ff21f623ebc7f90fad1f563fc87d4923b00a448e49ed833a4c024f4c0372545279641b8dec93c31bd424b86ee91270eec31692d5112527361dd88951125271e0c1808c9017130498144cf804a02ac02f44c9805a202a133c4cf0c661322130c2610782099a4d6c45f07d5268628983ec921f19d47554875925621d241bc90f106e249672d89218cce394a487c7fb121e2484491c719246d035e01780d6924319c441b890f11a220c2288c3e30a2121b634d886c92331fec0068c910d063122487c671121d22ee48c88ba923b1a441108200922f092c0e3490f906e243674a86691d552426078876d01e5241e33c8e628f0f0d4c098c7f902611e0e3c187c10f0d23de73280cb1c1d23463fd88d091eb1edc74b47878ff21e1a472c7dd0019237e0c193229077025c039483791ca489c41d8836907b1fe42e587170f5120de9118dcb106e222a41dc8370cf220f241bc8e5106e0d3441cc71b05e60aaa41bc83b2446237c91388371071237e911883711be377241bc83b0cf220da41dc7fb10761c8446688e5a44623946ee866d1d352396911867711bf19d46e1489f91b2227c1f7483b8ff620ec468c71b119b0bcc3b8483ba44620ec6ee86791cc120ee33b883a90db1fe438f886c917f37b46fb84111bd122c62e38458915b1c9c5dc48ab8ff217143d448a991de245a453c0cb1c49203e03d880e9133217c75548978b961ea2419c7fb10662bf2445c0cb1b7921f67298e9b0aa239fa43dc3cd078a200c1ad48738ffa1fe45d686a5176121be4378233047637ea437d2211b7121b61a787aa90bf396c2a88e8490bb21749ab8d9c90bb16942d08d9890af1fec0068cb50d0a2c7a426c7fd0ff200346578795185121260f786c890871ff4225483f9b42399c2d3843e907b382c0658e4a9077372c0648d849073487c6de4837a4e6382a419c685182120c6742882f8196387a403c7fd0ff61fe4403482d8d062e82415c7f915f22bdc3c98af49037060c07b48118aee1ff461086dd1849203e3fe87fb17222e6c5cb8b9517061d7436d8eaa901b389c3b0c0cb1d1d18ae3ca879324e110663fd84190c561d743ad8b888c571fec20c862b0ec22ef2405c18301250ad61e983c505fa0ad431548099d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x75c0e98ee111c6459463088691042278468c925d1f3e289c79a4c6187c61c74332865914ea3cd410481eb184b0cac8338b838b9248aa53ad25d13c3031c83348e396464aa22ecc6690bb118b62e48bfe8bb319dc921845f0d2635ac33a88e3041207a45c18a7514e221a443089e1113631847268e511042493447383ef04b2351c21d843d0d5a15e42ec8f89013609ec301862d0771238e921845f0142238c6b58ce7184a21a4926843d0b323292612c67507c61a4c38e89010d4207a40f6820506463094488c911055130966128f211e1a0cac6488eec984b4974612927308be34d44598c7e9a6b096457b832308be0f8c34989010e3a1a8421b88e712221ecc3d581ad0b621ed40eb87db0d560e1c37a86eb095e02f4245806299cf490c22f869319ce27841028d3499cf028447183e30d261c7432c8d6b03da0c8c93182a90352070c6308ce72621498e6b581ed06461a4c050871d24c649e62e487b2a4c735ac0f6867524c649ce89f832b2095498e6b581ed064602841f1869312021a8493152438142238c33a917b1ad6490c104846503d249ae434924d18fd490e05088e3213e2bdc71a8e331e3649749358257248644c459183db05bf075416f81c4a4d70284471909f07c61a4c38e86590386069c69a4d6b8cd235aa934c0c31f8535ae33b8d6aa4cf0a141164ca388be328a921c0c7208135ae1179243040a082469ac0a107c61a4c38e86590cea34d46308e531c9e3c8457b81c303aa49740d4904b018e49a489f4d3587c61a4c38e865911c634d40d481c31df2497480c8d6b058203047e34d358d261a840d68d35095e339c57b8d3099cf339c6104d6b9df2423492e80c7203134d63778d35080d339e22f8dcd1b9e125c257843b19ce22cc2898d6aa48702841f186930e3a196433a88e3045e490c9338c6122f6470c0e1845f035229d44f0889b03d60fbc19185130a360aa47fc913f01ce0cac001850f025a412a933c693045e028447183e30e3a196493581a90386308422f89e124ce07aa935c0a111c608bc349926703d62784232845f213e38cc78d8af70386075492e9041018e38d48989269a59a2c8c1ed49e190c2239c434924d13c1499e35080a1045e490c19192638d261c7437986ed0f661eac25785b125da0f243ed4c918b92324292ec3e325e5490e34983e3120134661f1930e9a2b00b409e48e387c61a4c38e86650cb1028647180a1197533f61be827d07b529667fb80c32279289e2328d14814302844718a270cea19a467e91b323160f7c22f8a7103d207b410483231e5a000c013905906562962488c7b30f5617bc66244a9841207a2050c6650142081410481b1095206d2461cd191a2e0f6a26bcd9d1b360f6a254c3170d4235ec33283dd0d26238c3348cfd0cb239f473f8af724ae1c7c1ed925d22ad028633283dd0d26238c51386a103d221a44308821249a239c33a866919fa19648d98e7d1cfe2bdc38f891119c64bb48ab8edd2486075492b83db24ba11946a3843d08761ab426b80970142180c25488c3077149763328f2d044e06d416680c32005495e34982570dd9490e57b8665036206cc0e181c506fa095c18783da8e8f1c443a387b091c719dc4714d7b8cca35ec14683f909de4bb291fc42503c148f62b880f2a46f032c0628fdea45303147ee522188ca117c7824fcd8a2a3f32779c46508be3bca5abc3a705552c8e38f82bd1645238e3508b5711c5487e0618feea42f032c7b64fe9893e3e4a775c49f08753ae6081801e9cd7104c75d4ded819644fa6dcc0cb1ee536d6063903e9b2b13a420349ad882e26b26c8c31703c136363508b569b0b0b0c1534d7b8cca1c341468289036134d6146870c944f1a8433a86691a6a35ec51391b29af734d46bac67718c135ce0628fc29ae30b1c0d942c9859231ba6b6c8b31ad749049174d358cd208bc3508d3519fa070c0e98a2723da462c349845f1ad610ec24b84070e1a1bba6b5c6930d4222cc92089ad081a101c2578d309acf146c9174d51819603147df4d47841201126a1c40d0a96102269ac6690d4233f40e181d316ae47b43498ce31a634bb43764d1584122aca685c2fd01e133f6334867711c643025e4cbc911793096612901899cf1c74287850d0aa616f2671c4af0f5d334e33a8ccf8cd24702663c7b30f520dec3ed4cc587021f6a65ec3150f1532ee33491ec922315ec212845b1221296652c91569963030c7754cab818e4162652d3491949328e21e85991945329638e8ca38a1e328628983ee993b14ac9714c938c0e0742648c56517fd32362e4850e98ff10ec24b931098d315942044c638a52143a538c869269249341f58a71087516f62d885bd0c95318633a86692155311633b8669219d3096195908c984319dc334909e982319dc604c6692181301e84e82331f012ffe38e851089ff13fc1f74bfb815a016a5fcc69304152fd609c819f02ba192a5cec0cb17392fae06480cb20592fa60658f0697cb208c4504bdba60610245e9c497081a291a5e4c80503d12ef618688928f5f108420347ad8f5e194c3d64bbb847207a25d6c6750cde42ba5d3c85507752e760628ee8972f032c7784b8f819642125c4c0cb210d2e0e22f83eb14ea226a5bcc23303d12dce0628fe896af19a45134b31882e3ae2597c1d703591cc63bc8730965706840ce80f29543) (ReplayFast.packedGroup 6 0xad615a872687d31c9432787f90ffa194c363808f08ea49ac0e581c71d260fa4177846a8e4f2dec5da446b87be191c31e86350e463574988840909960fc498784d287d34a3c38e871f0cde11aa15ac7271055023e935808f251e0ad43a283e91c8120ae3968b7c8e8b03fc38d88a687d31f74721871d0e3e229a15ad26b0396070c04787fd0ff2193c32986c90d8e1fec31e8635079a0f140058bcd053e38f438887150e26004c110847b00b223e41ab85cd07d10a7e39481a51701072e047864f0ff21ff432986c724d61fec321863d0396002c5e6882b053e03fc38788ad24d618f431a84750b9a2f0c91987fb179a00341eb83d30e890a7e3fd81cb179a0034047926b07ae0f4c14f8e410e8a3a6a14fc82b0ff6072c5e6800d011e193c3fc87fd0ca61b1c93583d707a62e1c23a829f056a1d16342868315f248fc5d0429f8c7a18d438a87210b9a2f0c14f885b1d110a7e3fd8bcd00161ca43bc8b811d3a0a7c3a24b878ff62f3400586430c7a2e1c38a8721115b38f429f88ac970f36fc1e983c505fa307470341cb839620ae38b882b251d2e163378eae905719cc3378ddc883300cc1a9820283974a3c20c928f03961c6c3ee86731bb9072e047928f24d60f4c1e281cb19be357417e80ff2606106441588a799d6381a415c64f0ff21ff432986c724d60f7c74986470c7a18d41e683c508ea132c2e6930f06b221743ffcb9309371e545e044198ce637820e5d28f24d61ff43fd81cb0ade15944538b8d17161b6c3ff8b87080a126c5c241cba4d6023c32787f90ffa194c36383df1d261fec323863d0c6a0f5c1e9930308321dd42048e411d663774212847519ea07842658e9b03964c3c2e9882a914f49ac2b785650ffe378475982d71c4d1ffe9478b030fba229a3d2c4410b99126e3418e9c837f39fc28a8e96811f1ff43fc864f0ca61b1c93583df253a4aa40df871d012a023c24d929d0ffe4a3c32983cd078a2e441aa87a5006a11625c8c63d07ca190c29f8ba90766172c5d9880f901e2e425d9ce8f0a2a37d4709832b1b392ea63fe8bb917661b6c5d44e8f9bfa38841958dac837f0254047849b0c9e1fe43fe86530d8e4a743ff83e524d60f7c74992c31d1e06fa5cac56f2605203e3fe8b95173506fe32983df0e464adc3238643037e0f141ef83d305fa4aa41e683c506ae1fac40752c389360f341e2809506ae023c32787f90ffa194c363929d24d60f7c74983d303864b0c17e8003006a111440752e98ade1022961c3df1d1f15bc95493029abb1db42b28722811f49ac94e864f0ff21ff432986c708f6357404783e507be191c3218e8f03ae4b0a747d28f0ffa1fe432786530d9208744f6408f806212dc0479353080d35760e1929d251e49ac1ef8095160227b25bdc72916f52c0e74687dd1d1d126e935929d0936193c3fc87fd0ca64b4436349ed87ae0f4c1e683c5160634e495846fd9c061f74700449b8c7a0f9432187ff0e4214fc38f864f0ff21ff432986c7253a11ec94783cd078a27b401a8031006e11240b6835b09361e0c7478e031d62357428a82391751126e3fe857709361bf41f452d5869a080a94ec3e50ffa1fe432786530d921b1c93583df0c8e18f494e4b958db62e52966ce65255637d23ffc3e50ffa1fe432786530d921b1c93583df0c8e18f43ff929da68212323ffc70f0e261c44947864f0ff21ff432986c724d611ec3ff8e8d253a3a3a4f6d2dd24d51ffe32787f90ffa194c363847b0e1e1c4c38a871107ca4a3c93583df0c8e190c31a92cd19be004c9688407086a03146c087ff020611640788035006227b26c0cd810fba35fa968c3df25514b361ef86470c8649cc961c435256f101c954c44500054a8e74e87dd1d354a763ee801294cf299c6eb52998ade1dd2949c8f105664a7a947d26b251e3a4c07f8e850e3620ba947ce931d563a4c944c6691d2949e607780909dc319e49584d39847208d469c47398ffa1ce2737c6671cdd2c363358e5a90f7116c36648339d2a37ec3fe81c31bae3b84401887b161a1474419493197ee24c2939c1d703852f164468356974b15dc3fe87fb178a1b6c5e64b5f8cbe1b1a5adce631c86104474e4b358db62e9239ccb5b0e722cd25adc5770ffa2d6c36e8b5e90871ff44218577173e1b6c5d0526b9d2649ac490c671124149ae72d866b1d29281632e8a04a4c719e472952438cde3a6a770ccef1d2a072c6eb4e938ffa1a2c3764e51862a1e32726c2811ad74bcc05d40b9817602e4145802282d305a40b6837f01c934d62fb837902d9339e2f585d28bb31c7c2ec4cd3870608b2569cad302262a22652c3ab0321324600d831d0219323638e8c8c98c3031c8974c458ca2000a612c8b7087529d60c482550125289e07889e18b160432488c66f0141238e1048a7103d5176616082a8814319a42ec89e1232e117c7498e9501421a846228cd31222289c8b288e3045e29c40f648e38386071c0ea88e2944f334c22f926b03d6082453a8f3492233a4c74a871d07c60c8c4888659184a459459182a905564b2415c88e3144e31841ed491186461c74326866318fe419c195891122c931fe38e927893c302841f1871d0cca19642ec8e931d2a334c4f083e30aca4c4491580030812021c6874c6184fa06c2513c1c311c7074c47149e18bb23a4c74a80a1188a334c0e181c703aa)) (q (ReplayFast.packedGroup 6 0x1c5c3d488d10b320c8c502808f045e0f5c1e983cd078a383c95983550b9207b4434924d106210fc24b8aee920f004c04783d7078a241c12f888d0cce387a483c0131b0204c44838923140a023c3fd863d0c6a2bbc6ce885701fe06f444685cd1c261dd470785a1080a31626cecaef1b02281404786470c6a131c0438abd14761c9a483ce27111a378442b8906924704c450287fb0c7a18d404189230b993606009808f0ff60f5c1e286530d161dc417d825e919718f431a85030b9921266c08df48027212400988cb17b136060658de491971a3427d8a05011e08bc3fc86e3183a2f24577864f0cba196c24b87ab0f520c8c2cc81ed119621a2009c0131ad5212600988491ad719a47594aef8ffa2bba424c8490cd23a32424c68d0ff21c743d587a9064616644244d5795f60644177927a90932124047822f17b249c424b838d0dc5315632d86589093281462a43b38d1a2814323863d0c6a21241d9848d0b9e0d4c48e401397b2355c0094d5d8d1619626abc65d17932814047822f0ffa1fe437186690d161bac9908e770d92125c582c45b040a167e5e4843a83df1c84155401397b2004c0f74083960a167a009c1e30c86191c2158857011e0f7c21a8791140a18f431a83d7079a0f140018d570d16098c012802d01060d6c2e9816d03ae2c140094d578c86191c21583df03c6023c0018791140a08bc3fe863d0c6a0f5c1e28727004a009c13185d30dd6125c2028d570c9e196c288885d119621a40f683310cd236c2465d24d087e39cc71788cb1cc9355e3fe87f90d9201443634857811e1ff41eb83c504be097434584c10dd5167e2cf87c110ad350e41b83df011e2c760fc8002960b1ff43fd87f9163a1f043c98c33186e1a145824b1d8ff221346928685163a1e5457f4d258ff61fe4635ccb30f2a30aa009c01318d604ec09093811b5931ae3fd8cb50f8230e262bc3d7078a071412f41ef9a8607ba5ecc6e30cd219b470092231bb907be0f78b5f8e4e2af63fe87f90cbe2af2393ca050ffa1fe4323863d091a2d7a0f7cd25183a0f7c3c88a050ffa1fe432e81ef080e102424b8c6b0562116c393868b0d9208145ec87c1255631563348e7697b30ac432e8725140a1fec3fc86430c7a18d435c865902f214142a185cd0e46315462b82c10e522f62635c6691c0107be32e808f0ffa1fe43488d570d9207bc6354d578cba0f7c3c88a05011e1ff43fc863d0c6a1a4432c86c903de31642e685090811349669286691d5d349660e83df1a4a1c4c32d86591a871a2c37146fd8dfa37ea692cc1d011e0f7c692865b0f22281431e863507ae0f341e285cd1aae31641ab8d4306b5355e692865b0f22281404783d7079a0f1442e8c6b06ae350e38a86590d164c3c1314c6b8f821fe46354d258cb61e44502808f0ff218f431a8691041a19640f787130b9a31643e08c6a98b31fe46068c590f2a315a675c69113d931ae60a879318253076334866b1cc12f3674a84111cb52e863fe83d7078a097c12e84bb0dd520f61e683c5107928163478ba1140a2ede41b83cd078a2edc7298e9d0cea3a6c468883d826220f41aa4bb7906e0f341e286690cda19ac7308dc31cc604c441e888d06a928165d0868f0ffa1fec3fc8a050d8e193c5db86690cda19ac7308bb98aea370a5dbc7fb1ca619d433c8e9b0aea373a502cba1176a24843c88a05106e1a3c047822f0ffa0f341e2845b176e394c74a86750cf21bac25d8e9b1b9e125c22284411a9a22341ab8e17065a07b4431927f00ea031c0b8813f1b412ede3c888370ffa1fec1e683c50cd219b43358e611b8622341ab8e0b065a07b4434934907d619fc33e8c30976b20dc4f2866b1bed28165028ba11c5619ac71a4bb383ae09d2455c71d11552ebe2e38ba98aca14425d2c3e100052e863478b8b0dc62e4607f883195f21b8c4468c6b0cce20c25c6c7170dc51d163a28e9a95f32be49258dd697171ff425a86ea970f19cc6ec4b7f9152219a424c08f0ffa1fe436686c703de193c3d543b3811e1ff43fc87a90766193c42448cb91964d245bf4b818a2a14025bfc51507da350c2804b7d87be4cd25bdc691044200a40ff4af98cce19cc6e749ed8cbe1962486c3cd078a0bbc077931e915b03fc2e6449b8ff2213436e849b172521ee102887a914f0f7c32383d71ad5216e46088da905b032c6fa449b8dba126a415d23910d11d163378e948e572e943fd86470c6a132c4f68bae8e4f19a43338eaa811f49ac0478bf31d261b8e486846b8cce490a15ac6db178d023e947808f053f1b8c36c800c8397032c710408f8ffa1fe432786530d921b1c93587fb0396070c0478487056a00340058bcd00260a7c74b846b10590ad615a864f0ff21ff432986c7011e121c23a81cb03864a3c36487fb0e56082c387872707e206943a7472789fa2c0c393853d018a3602395c64f0ff21ff432986c7011e121c93584750396070c0e386c907be3a4c32386430c7a18d41e681a508d6101c2048727099603b42828543261e05b407047278c8e18f40a6446b8c9e1fe43fe86530d8e023c23a8e73090e349493581cb0386071c364820508b610949a98cf1012a37f40f4886910424934022843b012e125c6ab83e9a4f24c0a15ac08f24d6072c0e181c70ffa1fe432786530d921b1c3fd83e90eda069420483f1056a2f2c5bf872b176d) (q (ReplayFast.packedGroup 6 0x22cc47383991cc61edc35586af0cda19ec1028dc318be0ecc21943998d262bec1cc467f8cfe268a496c0551092191c31e80130916190c215867f0d02268c04a845f0cd638aa3ddc7fd0ff21eea04ac7fd0ff61fe461f8c4318821cac3948685168e02545eb484980264da2406c83711a221223dfc45f0e551eee35386a918b51cae3fe87f9187e1a94621467f8cd619b460e8dc305f64b8217fc667161902560d28b0880ab1ff4323863500aa025417f86930dd6131c57d867e8d0319ac723467f8cd60e663368dc285ff199c02a8b0c812b015404a866b1cc5015604a805505fe03fc42b42ff80aa025417f866d10ae22346f042ff812a203402ac3df0cfe02543fe87fb0e56268450286d30d26267c376838d0e3e1c4438b84c115de1eec334867d0d02015459081bd1801015616a81c5036e1ff43fd87f90c8e0f4c1e68e8d1d5e032433e8db1001a32e472683990f7e28740cd892d125e4a6c44082dd05fe0c045f18a4505a6069406680d916de015454d4aef940a267c38b81e317b12b9e0628d62957b086c0d84a0587be28145c692be940b26843338e851cde1cac6fd8af91b1a1ef475549a18e3a03fc371899f87be1fb2437c86f1aa91cae206872b081215940098e81124b03246d28a3f26551cae1ef867f00261cac95f886d0e3a4cb2395c0131ba6200c1ef83d7078a1eec12f8ea1261e1caa3ddc7fd0d261eec37547bd8e2e2fca3ddc7fd07ae0f14260869304ba1bb2106c63d079a0094016816c83eb075c011412f9cf6117c72140958f2219f40068095041a1e543c987bb0f7a07d433f800d00261ff43fd86470c7a18d46568c3118f6174c09781350922043c54d8ae700760e7c30888ad82a20ac6393884083eb025410687b70cfa00343c987950f2210343fe87fb08b61aa433f8cad18622dbc1fc863d0c6a17343fd87fd133e0f341e288ad0cb207d41ab9255056122b63fe87fb0a0e1c4c4568c9892431f74754477b8ef63662456c3e71c79083633e87fd0ff61fe41064727893205f2158ce7308be38f204ac67d0ffa1fec3fc8095041b19fc65c40958cfa00343c8879300261ff43fd863d0c6a19ac334867f1cae3a944568cac811f49541ab4013812a28141068e670026023c3fe87fb0cd219fc33e86810cda0ac473b8b210e4e371a3b0c32d03d90ac63278a05041a37c47338bc90e361d84707420d8562083404a8df6841b0ac410683d707a60f341e28bd901fe025446889199bea032c95942b18cbe0ac244ac1bf07dd215e6b58e9c8563215c345820d0562125c047822f0ffa1fe455e48078ff2201a43dd26f0875214e665885290af0834009840d081215bc37148078f521eac2cc832324e11d1620687fb0ff2201c3438683164d100674e86671d590ac6009840d080d083632f820d10ae2bbc492801308020ac21d9c1d703610ac6047822f0ffa1fe45da83b3176a083404783d7078a20dc42b8aef04c6004c206822f079a19543468745040a1ae40f482b110d22d6c926843f0b321e0c987835a8e8b1a34329820d10ae2bbc009808f0ff606c40eb81bd0ee21d142068415123233dc67787dd19e9215e50286470c6a1314263868b15f5083641b8013011e08bc3fe87f907ae0f1412f825d0d162bbc99086c9092e021c22d82050b3e28ec44a41f18cea3aca009c20d0cba023c3fe87f910f6004c34881f10d91004e0098a051cce083432e8df71242215c5828aef2642125c22d89a108752c16009887b011e0f5c1e28263005a021c6d080c9262239fa490c01310f62c145778920960b281404786470c6a021c2634abda6422c14364492192423a524d0c013041a1974047822f0ffa1fec3fc88bd100a07a410286c90362194c34581bd1d2a1dc4921487b947608363238643041a2af41ef885710f6125c5779303080e10d4001808f07ae0f14131807903ae315c076801c90f726846238a050026399c1068df710f6226c55e8e350dc603fc0df83ec934328140098e67041a37dc43d889b1c6a1fec3fc865b16be194c4d0874a988f1a2c5af487b811e08bc3fe87f910ca22dc0f4887b08752af60098a05011e191c31a8e53157a131426382590cf2373a55ec013157a190c323842b0ffa2bbc6248c470daa3a5255eca05092e2bbc54543b38d922c14363420d841a004c1d98e96841b1a4450287fd0ff2191c31e865b041a1b1c110848c8767004c1d989239d361b8c33b92231b9d0ece39280131c6a28147338691106e1fe4321863d01fe04c473f81bf076614fc74e85a1192e32543ca8d43184d004e04a8012920f193c5f948318ffa1fec6278b0b0f0f1a146264131906e03fc31e86350b9a1e1c2e74013802620c40988761940a032c9138e648e4f06f43b841318026360441887fd0ff204c4913865f0d921b1c22d8205140a032c96684970cce2bbc742413180263604418890702621ff43fd87f90e4e1dc432787190d921b1c102845b0ec20cb44164761811e08bc70181e910d2493421d8667092e2bbc756472790620a440098d81120e04c403d8923011e0f5c1e28727037a237c12e47279062004c6c089070262248c0418abd0e4e0f744f687190ec1248e0098d811062241c0988a050c7a18d491385cc920f0a443fd87f9079a0f141ab83550e2e1ea43b885c90cda486a418cd8100260f341e28907106223441ab48318ff2) (ReplayFast.packedGroup 6 0x19a47524095812a1a0c220487d88be1a12419c651261e0f5c32687fd039e1bb432883c5265e0972418c6630cca19343fe81cf0dd6125c0098ea31c7a117c21d88b3248226b467881d70eb719b46ec474580261fe47488e971c6a36843db845f0b4e31da342c0131c6e118468f455185de03c22a6c6470c6a0f5c1e284cb04c61ce2220c7fb0ff232043528b52881f1ff43fd87f918fa31ec3948bdc87e700a496e42ff80ea004c323863d07e6122a103ca211a39073e0e782070026199c748420780ea073c10386671ccd081e33281cf0cce38d422f8207120e1b8a103c64700ea18f495e82370ffa18d42628a8b0daa319a0f8c7fd0ff61fe463e8b110d0a32020e8c02702aa01820e7d2891d563a545c882fe80eb073c3268075106e2e2c37141cf934201d603a8a45112e0744327864d0ff2190c31e83cd078a199433181a70a7e073c0f887ab106623341aa926d0ffa190c31a83c517161bac37684bb0ae2296c5d041cf8c9a225c52280750cca198c0d3863d0c86074429f81cf0026191c3218ea11c6e3a8c7488b8b0a2a10ac72b8411106107c632386431d5a390c7588e9d171614542158b5b1061073e31e80750cca190c0e886630a7e069c52288970c9a1ff432381cf03e22e2c376842b1c5639747298ba10a2a1edc3a2883083e31ff43fd87f91c763aa474a85150f6e326c64f86851631073e31e80750cca190c0e886630a7e069c52288970c9a1ff432383ff0856073c3768e3b1d523a545e685151061073e326864f174215d433581bf8cea3a6a03ac0750c9a06fc5c589e50ffa20dc32786ed174215d433a8e00837f225c03a8dfb006e311203ac64d00ea2e2c371890700eb01d4327864d03c61ff444b8e5b0dda2e842ba8c1d1ca501d652288970c9a1ff403a86ed037e234441741bf912e19343fe80750dda243a03ac1bf03c629140e8864f0c9a004c3fe86470c8618f45d0857500ea073c96985510d4a1994331842b0a7e499443e8c031899073e327864d03c62e842ba8013039e01d431a864303a2193c32681e3174215d42b881bf148a1ff4323863d04121a943548c710cea34a423b86630856390429f92651d36104462540758c9e19340f18ba10aea225c48786350c860744327864d03c62e842ba8571045e06fc52287fd0dd612ec24b81f10aa215346ad81e910c649fc03a840f040e0032207c1d10ff6081c5bb867b10f9081e5228897073e4a7c4998855019205f20f8c64d0ffa1bac32787f916c62d9c10386a3169a11043d48b610f2607c2103c013039f19d475241bf912e074432687fd037e081c0e786ec840f078c3fc83cd078a081c468883d1c3e0d5c756832d1685081e3fc86430c6a15c444c8b64839f1fe43fe81bf16e21fec5ba800b03c6225c0e8864f0c9a190c31a822f174215d42b88b6511321d6c37584bb1ab6125c50241bf83c6225c0e8864d00261ff43fd87f90c8e190c31e866b0cca198c71a842b0a7e3a5474881bf18a21bb41038c9f1936103c209827517420ee40eb81b711fa2c6447981ce8aeb1fec2ba474597661d12522c1d10c9a225c7428b8b1c9619ac73f4a0580161fec3fc81e916ea218c93f807500e619d433d839f0c2209ec271929307710ad600587fd0ff20ad45d8489788d6225c0e887fb0c9e1dc43399218912f11ac5028673112d287647086ac912f193c06588971b7928163fd864f0ae9189e3c880130ff20f5c1e683c508ae00d4015803706b608b42ce87c10c4d268e00686a3001523d6006800b0dee23d24d0c64f17e620da466c64f0c9a2fcc44b8837107922ae3378ea4912f1fec46648338c9e19343fc889690231e4c56247eb806e080a0e8c64d115619441eb83cd078a07441c687eb262220dc1ad883300f624b41319261101f2044407492d8ca22c02419c65103a24c4441b883290931a8c59d4833960220ca3a4c02b08ee11520e8c64d115613ec32880130ffa1fe4323863d0c6a0f5c1e683c51092159441b874906ae000c01a803100561114227807b25b6064405d92f502da0edc0e88665106e01ec1e683c506ae1ff43fc89a1186630a490a892d0f262d6a0e8cb3b1686297459f8aa50bca18143c98115073e07424d0c83700f60f341e2835700261fe44978e911cae38dc90a8411125924be35386a5183524b641b807b079a0f141ab80130ffa1fe46078c1318161a8c6d280c71c352126328864f0a22113c00147498cca24b42b288370ace1934455864f0ffa0f341e288490e92143c2e3835b264e0bbc5d086ed0dc524b62b288370c9a22ac32783cd078a0aa41ad8873806a2e92424c6510c9e190c31e82c10a92000c227850e9067193445586510c9e18d41e683c50fd64c440c8835b05524c9c42480ed0cca0f5c1e2864d071a098c326838d0c8e190c0d4842b004609d442188329093193c321863d0a1a03cc3a480dd0cca1522340c6670c8e0f5c1e282630c6a132c340829f10e51a0622d86810b3e37da340c2391bed18a600986470c7a0f5c1e6822d092218a443986811a4608e4683468188ca082422e8dfa8cff0f5c1e68013045a12846fd860b13ae01ac59643998cd624b417f86470c8618d41cc845b07f210cc33f84c70cda370c12c927287330bfc1cc867f8ffa1bac32987fb0cda2ee460e439985fe19fc340884900aa1fec3fc86470c8618d424b84c70876)))) (q (q (ReplayFast.packedGroup 6 0x23a3dfc7630262081c24b8407081a004c748840f24a638d23b1c131040e125c20380131d22103c2cc84390b42169c3e08e7f1b4203fc3b18e3511c61e7692e8d1c8ec73a6c0098e910f221ff43fd87f909fa3a5c3db800b25463a5437586530a1e0fc43ac8c80840f004c748840f040e10ec21f883f08ca168468e925d1cfd081e20787910c7a18d445988b9117a239c4548805040e173473f85a1011e103c73f85a100263a443b187950732244c68e408f80263a440f18791079a0f143cd81eb0f6e1a9474b808f10990e6609883df06620e623b1c0131d2204c41ef86470c7a268c3ce8237066212441ccd2f31b41081e45e8805116623740098e9102621fec3fc80ff1d360e6427e82071d2e1edc0058759191d0e660098e91081e1ff43fd87f90c8e18f42458e3508be08dc3ac8c8118f61e5435281ea840f04c407f8e9b00263a4403a87fb0ff213f474b87b700161d643b18ca70e5e101428992e2826301d41cc92630c8e18d409884c7098a01d41cc88370026373c6fb8e9104b2081c10492731a3a28843df420780ea0e643238635098a131c57d86931d3a09640e3840f106e37dc24b820725560cb41778e16840f004c748840f08be11941038e34826301d41cc8dcf108620c4098801300ea0e6474888371bee103c3fe86470c8618f41eb83cd091610ac71a845f046e2d242cf8c67187a08b411786dd179a09d492d9342906301d41cc8e53081e1ff4545849f0de209646a6413187ba210c03a83991ca620dc6fb840f00260f5c1e683c510620ecc939822d045e28849798d4d04c6368424f8130906301d41cc8e53106e37dc20780130c8e190c31e843307f2116c2488a211a9a20c424f822f0b3d210e009807507323a4472988371bee103c1eb83c5040a082468e83b30f7e0f7451092f31a9a20c46d0849f045e098c098c131071a1a4c74e47bf8c8e190c219801300ea0e64748840f0c7a122c71a82750f7d20c603a83991ca6103c6a6849f00263a443238643086618d426393431d2a210c34083f904e9201e0f18d3910dd1f9e0098ea5041234a2207c40f00ea0e64733440f881e399c3348e7701fe223447b477d80ea1c5c4cf46f9805a271a20cc69b083118ae3fe87f9001a2f1c3c98bbe86cb15bc17e41cf8ff64a62097cc2d02262a5a04ac033027d01d604a80750c9e04bc73b8bf300ea025432687fd039e1bac323863506ca131a097c075012a04ba207ce670cda371a1b2cafb1c8e19e46e3412f8cd2399a04ac095025e00a4622412f80ea191c31e92bd025d04c62d3833124e104be098864d0ffa073c37584970c9e1bb41178807012a01d400986650cc6103c1b2812f0c561be493885a70b42369492e8e808df3004c748864f06460cb40418e1b03520aa2315c0750c9a1ff40e786eb092e193c376822f0262201c0978095081e1fec3fc845f134638d431586f90ef732cc33d8cae8df3117c04a80750b4e16843bd925d1c6104be009812f1d4d0d9632687fd039e1bac24b864f0dda08bc40386d300261fec3f7859f087608dc10288b3117a239c40281ed06ca0e4c4168ea7199a3a7475886f9094618143f38935139a1df42208c7a905b0c8c3e08744881f01d4328863d0c6a4bcc2e94131812a04c417fc65125e504c620780750c7a18d41e683c50262362470185d306b6169c426874505fe316433e8df68e8b1fe411b8c770f2a1e02207c0131bf2117c3328de884a71a9c2ce4095878a19343fe81cf0dd6125c32786ed045e025440383cd07a60f5c3fc87ab02620d4c1a892b30f52172441641318ff2193432787ab0f521ff40e786eb00ea18f431a83d707a60f341e288030b9e04c41aa8d57256104c631e87f90c9e19343d480750c6a173c3fe81cf0dda1bac1e983c52446094c436813103220bf493d409580ea004c323863d09221ff43fd8635012a174c20787451b4a3a9c74885a70eb731d433d8c728e8b103c31e863500ea02542e980130c8e1244418875b0e8a128a3adc40f0eb622523a2c6630cca01d400986470c7a124420782370c6a02542e987fd0ff61fe43a288338f2631f433d8c809063198c332863d0c6a01d404a85d30026191c248864d0ffa073c37683cd034e0c2c97a875b01061d123adc1cf244621f474e44a38ffa1fe4251440f8cca1a120f8c013244620c204ac0750026191c31e84910c9a1ff40e786ed045e1bac24b86650cc61a1411b8095081e3a5c75881f10c5637f4911875a881f1994342864d0ffa073c3758497002620cc7488e9d081e1edc10292850875225e47388b29067025403a80130c8e18f424886650d0a08dc32687fd039e1bb411786eb092e07c441988950f6e18ac6fc48958c9a1ff40e786ed045e1bac24b80131d4e380c69682090b3d20ce04a80750026191c31e84910cca1a140f881cf244620cc43ec66d1bc120ce00987b7106319b46e9440f8cca1a1433180750026191c31e84910c9a1ff40e786eb092e1fe47488e351a3a3a743db8b55087608244598df7176a248c92080ff1129025633286850cc601d400986470c7a12440e787f9034e02547488e971a3a3a743db883316aa488c1048df6812b06a40d386650d0a01d400986470c7a124432687fd039e1bb432787fb0c8620c441981d7037a10d43b88095081d1a161eb83d3079a0f14342846510fa343204ac013012a) (q (ReplayFast.packedGroup 6 0x18d42e780ff245a11742a68209088115364168b5088bb37d42d18d8883f31fe431e8635079a0f143c0404b826207cc11b859d03e2103c00987fd0ff60f5c1e6804b263a1a4c376879d0efa23e411681f90882119463d8b5104121d647004441881e08dc68389111a5107e624b81f903e60f5c1e68013045a08bc11b859d081e10ec22088bd100a19ec11b8d1d095237da0fcc1f3046e16743df81f0809704c41ef800303e6167411b87f90c8e18f431a83d7079a0f142658263262207e440185cf00961eb41aa8a6703e21b7436d8ba30d460ad20fcc3d7078a098c11b8131081e004c1e688f9114e08b42a68465246a1804683823919f5012e09886470c6a132c98883d7078a07cc131859d0ff218f41e688030b9e1eb41aa8a6700720f1431a83d704c6191c265823703e21b84025877a83e708dc2ce81f102620f7c3fe87f90c8e18f431a87e7000600bc01985cf0f5a07cc0fc80ff25ce48b426585770e72117435486a71915167609883df0026191c31e849112de20242ce81310c8e103c11b863509961a049818d3b0ade24446ad48098c8e18f4009848b0922202498e46818262191c20782370c6a132c34093031bf615bc4888eaa906318441cf92fc8d031284340482d8db61b742cf480982620f7c323863514424bcc3ce84ca8fcf01d438e92be8cff2a145678113182d18a62e481388a9b0f5c1e68013045a08dc3238635078a132c131862919f635542a682091a7518a600986470c7a124411b840f0cfe18a23dfc3d7079a004c11686470c7a124411b8131081e18d41e2846519f6341c4888d290efa132c13186290aee1802352c7fd0ff21efc352892f18311a963fe87f915a61a945688113150d1efe59d8a6102262a9a3deca4f1556046c552479d826201d43fc863d0c6a0f341e2899f0f031c7c38e83550b9e1eb23bdc6671a9915de2bb92350ffa15dc59a476380d2019c2cf475b8156007a3a2c69b06a608022cec0130c8e18f42488a21091513f635186a5166d128e0a887550733332c42342538dee3a1211bc01300aa3a9c09882371d02094c0098dd310062e0c989425380ea01540098ea7026208dc740871d133e094c09882ef115d094e03a805500263a9c11b8e810e3a04c41ef86591c36031c5c18da4846f004c02a8ea7124a004c6e982370cee3a9211bc05500263a9c3de813083e3268c11b40ff8ffa1fe407f8b4f16d61a8c5b440ff840a1ff43fc92250945023e39082a880ab04c4047805501fe2f640f842078dee23920f8c13100aa03fc04789231bed015602a808f1bee04c41ef896f03e101560f8808f002601541038df880ab01d402a81f10c7a1e4431a85cd011e103c00987fb0ff2191c1038df50b42094c041884d18b20e643db86a30d4a37f43a2848b07e21d3c0d2859d16d90e663fe87fb0ff21dea103c02925ba04c20f8c63d0f2218d42e6808f0026081c1cc8df91d2207c43338ea0876f223475243998026191c31e8491011e103c3fe83991bee347423284a3046e1d14639830b0daa4b9c74a43998026191c31e8491081e1ff43fd86670cda0e646838d23244634121ccc4650eb5081e00986470c7a124420787fd0ff61fe41eb83d3079a0f142d08e7f1d02230c2328833046d023e3c8840f00260f341e281e3011e081c2cc85a10f8219b433483991b963a34446835709fa0edc74044fd840e0e6442e88f902610ede20780130c8e18f41eb83d3079a0f1424888c308ca1e021ccc08f0cd2103c10385a703c604c400987f90c8e18f41eb83cd01fe36c41cc83b7092208b43f382370f262d521dbc40f040e169c0478669026203fc92e8db084a704c41ef83cd078a20da103c08f0f2204c431e8635040e174c2e680ff04a60e6620780130cd23a942328bdf147a34a2129c013026203fc27d807500aa103c21e88b32482239c3348ea507d6202472087b7147a244c6944207811e004c3fe87fb0c8e18f4103848b0eb6081c04781e3081e1fec12983990f39094e0f189a308be1e441e683c50cda19a427e8dbf178a3902103c08f03c61e44098840f00ea004c323863d07ae0f341e287bf08b6081c2bd80ff106208b405f825306ae1c84287852d105a05bc3b183b6905b11943348d2884a70f5c323813100ea1efc22d857b106202fc0f183cd002608b410387f90c7a21341fe852d02de0edc12987628f7f078c3c8801307ae0f341e287bf0ec620fc2518745105a08b241fc0130c8e18f44188490906f4bcc1ad48318f7e023c0f18791079a0f1427e882d947a0d6a3dfc08f0ff61e72103c08f0ff6081c3cec00d0cf632d2103c07508b6023c3b182070a260ff23b1c08f03c60e663c88013079a0f14336866909fa374c5e28ea4840f078c1038791079a0f14336866909fa372c5e28e8c840f103c09883990a02152c9818497087e22e445e88a9100a13f419182068733231c1cc832309fb213433d8d2487332454432820783d61aa43cd408f881e1e44098807500263a4410384972606152c3b187bf09fa116c2328d1d07fa144c465879d1cfe0e6428088c710ca2454047479da62204c227ec7bf0ec6004c748840f0f2218f431a843d1166239c418882d0b9a13f474b87b712261e72416c40f0ec610f445e8805117222a400986470c7a023c4168399092120c645e8805117222a43b187910c7a18d46d085d30662) (ReplayFast.packedGroup 6 0x1dc329804b00162e2c0f941cb80ee194c025800b17160ebc07f87fd079a0f140f886270b321e6c3db81cb06ae07ce38a871b183a3a5a0e5c849168105f602580770ca60ebc3fe800b0dda2e841c68b8b07c201d43238643076610cc95483f88263012c03b865300160e341f092a8801701dc005870f0dc500361cc8150801703fc098800b001a004c2008ea0801b04c407f8013001a23d4751400d8262002c00680ff002601dc3db80cb1c361c6c23541318026072c03b81310e3605f470d41cb801a01dc098871b0e1e03fc0f987b7039507ce03b81310e3608c40f98667075e4d12118c0ff03e61f943f183cd078a0ebc03b81310e360d5c3fe87f907ae30cc36e86db1732308c12f8263036e01940448ac305f61fe43fd8c370eae2fbc18182dd0302215444141f380ee04c438d8e1f02fb032c006413188d63aac3ac846b001a03fc03b817d02623aa20bec17d08d63aac0098ea1001a13ec07f80770ff61fe439287b70e4630dc15081f282fb03fc2358eab0fbe1f841d786fd0ff61fe43ca832506620cb470f875902fa07ce3b28c0482fb3aac00684fb075e01dc02587fb0ff20f5c1e2829d17ce05f4653885f05de4c0c12f84b7100e2f2a0beccc90ff61fe43f783d7078a03bc07682ef15da292412f8dd702fa0c145e58231174d04c638a82b4801b01dc07f8013001a04c4389871904a607cc75087dd1d49094e4908eae83e700341d7807702621c6437e80ff0e42094c19683cd078a0d5c3fe87fb0ff21edc61b8c3303e63aac3bc8e9484a70a7c70f4131801a03fc00983af00ee0f341e28df51d023a14137870f0e363a241ab8e13065a04c2006c07701fe004c005800d0e1e1c6474487b71d01003603b80ff00260edc0068e911d2a39fc38988f4801b0f341e283af06ae003403b80ff00261fec1298713081e37e470d8ea31d4a0cb43bc8c38881f002c00686f708031edc75442538026094c74043b780ee03fc00987210e2a3a0447a8e84875f012c1b8c03717490ad6065882f053f1f74712426f96063a1211bc12f15c5073e08a8a7a81071c64996407780960f8403a83af00960f8403a807700f71a5432c407780f6073c00980771d4237e407f83d7079a0f1470d8357065a203c12f801300ee386c1e683c506ae1fec04187711155020e07f804b002606f406580c71d223a046d285c70105073e00980771d4203fc6fc83cd078a01ec70d8357065a073c025807507c21964228844d046d07e60fc8b98846f01dc00980c71b4a1fec3378ea50ede24343b841f997361e4c5c941cf80263a8402583e100ea1fe41eb83c504be4c945cd8b990f261964226849a80f701dc0098ea1002619cc33783b71ba501de07f804b07c201d403b81cf0cb21a5403d87b724aa3aa203dc1f900ee012c03a83e1039e196434a8dfb00260f5c1e6807b045a00ac025807507c2196434a8237111a1b8a11bcdd70cf24b7472d407b80961a5492a8ea900ea004c11b845b088601ec3058477036a38ec15682c11af2146c39983ef2692240a03dc00b0ffa1fec3fc8b7516e21abc5ae88ed09aa20140f387590cf60e74137807b0c1908de92a8ea900ea004c3fc820d1a46182c5aa81eb08ce218471d88dd07fa06d428982ad0e650836025820787c24d620fcc077009601d41f086590d2a37ec025807507c2196434a93630a39073e02583e100ea196403b804b0d2a03fc0e787b71d52387c03b804b0d2a4cc40618d78839f01dc02586951bf603fc70f832d079a0f141ab87fd0ff61fe46198c370cf6012c34a8e9480f724c41dc407780960f8403a865901fe01ec2cc804b079a0f1403b8793001a07c422181cf06ae1b5c3c141cf81fe01ec3e080770f6e1e4c02581f10886073c446846a839f1b4c1eb83cd078a097c407835724aa2e1a03bc29f01fe01ec3e085990da6073c07f804b07c21ff43fc83d7078a18ac6198263261e01da0e7c6d5001501ee36980ff00960f8403a87fd0ff20f5c1e2807b0cb2073c235888d04be49540fc8207089a2f0436e8cae840f282415a41f981fe1edc5c341f38dee4a8a0e7d25511e901ee03d86671bed01ee07f807b079a0f141ab8131065a199c70b41318f6e002c3fe87f90daa30ca03dc3cd078a0d5c07f80750ff601ec3b78b850262073c712832d03e6032c5818a07018635fa0f9c04b07c201d40f88c2f088e19620e7c2070fba07c402583e100ea19642238c2f065a385a098c13101fd01ee03d846a826338041038df680f701ec71080cb0ace3a2203dc7fb0ee20f341e283570da601d43fc863d0c6a0f5c3a5874d0aea097c9138cdf101a03bc09881cf0ba201ec5c941cf80960f8431e83cd006a04dc06f92f302dd04c691386d3046a222c90e40ff81fe398c200804b0d2a2e2a07fc66b1d39015639085108097012c02a8e9d0262215c33681cf05f63782025c1f30b3a08dc09883df081e01d4009863d0c6a0f5c1e983cd078a000c0258025005a08b40fc846506e21a142bd83fd041a173c46185a301fd0836098864307a61594988852d010a043407941f980ea04c41ef81f30006012c01681f90cb21e741eb83cd00260094116820d046e16740f8840f0ffa1104988922b010a1e9c3528d011b523624104854c888304c40f983df0006012c01681f917e61e741eb83cd0026009411682370b3a07c420787fd0c7a))) (q (ReplayFast.packedGroup 6 0x3152555c7170d1a1eca451c8a308052a9622b84e508b12a862f68490953b0824232857e88d708ac32f8919090e1b2c23586ce9537199429683fc952f109420445bd869a00cc16082a30552194c32792d5040206cc13e83a7043216f2547c51301cd2a2e16187150ea52a1e154830f0555189e1d081b50c4e31ba533c42325c5297e29285570a1505e61ee817885db0d1417682aa94bb376c3368e9894b7192431f848b1489292612f808a948b068c0cf805c942719cc72c436587a206741e181a101e20d940794a098cd619e46e64a078346068400f48ab8a2a22ac5c04a05833a068417d80f093cb068c0ce808c93ab068c0d0801c938f068c0ce84b7011926de6c9841319a926b61e883cb07aa0f0c4d1cee11bd51f160ce81a10f890ac6158814e93430a6c078499f83760b5407849318cf23442497c1a1033a03c2494c41708223382492c71f06721eaa040c4eb0101248e18b830f03892486327865306fa0e043674919845606d248ac24b04aa0d52487c02d0306237c486c1370be205ba483c3cf078e0c3c481c1b3035a197c11648fd804600742c384f500ed029e18685830a9e335c05348f787c60f7c1f08619098e19042b848f587ba0f7c479c6490c8a10aa472c5870ae1238e188827f037a0782468c72111c60aac1d281910ac22342471c721075203bc0c888d18c2e144215fc653038e071415382ab074609fc18b82bf00e923362c685850811232e3bb87710ab21e3a462c62f0c76132a461c229044a01d2457c223044e01d2455c8c507d9229e25884bf101e01dc211840891430e041ca473587be11d434783f9123e27b436386cb084610842fa8735045201dc3eb84b30f3e114a44cc031096e1152407c3df080a203c1fc85f302f122563bd8d950e151c363868d9525d9224620393030b0e10d2446c28308a21dec203488b8ef61c2c27b80209107054c3a7487d85ea071a437caf7016d21b60eb83b324e62bdc0d9825710b6002a42fc6650365216e42d885d8626071242dc01d076207d242bc7d50fb617bc3d9484d886a1022424c5ef0fb1211e27580be9087092403a483d843620f241fc4e908a207fc109821d25d920f60ff820104621f82040c281010202ea41bc5930b1e05e2419c7ad0f661c443ed45a99122234c2d4482f8dd6208e379881d85064bb2409c61300ee161c2c28178901f05f430c81790b0a01da406c665123e115c1fc858d0c2a17ac27380769013101c98181bf8c2606fa403c46107d5200e2d090968ffb087432f86ce8ff7186c65247e184362af43be87e103691fe601982008fdf216c3e347e186ea1f823f3c69703fd1f8613f80748f8317ec0b747bf8bee05ba3ddc1b5062e06c23d3c1df03611e7641188ec8f07077c0d94781882e0faa3bec21b157a0c5c0da4011812e00423bdc4f30e151da60eb86fc8ecb164c3c7473984b2071a395d13f082644c2382c5f300ed0a7e166829e8dfb06c41be81b28dc715bc07a444d8cbe1a4410c83c9036a0e0422646e1806e115236ac3750369124e27284ca891f124c31d848e8d7b1dc43bb85890f1d1aa640c88a08d4f204c41246a588260faa351c1db038118d631a80d68d0b0e1403a46818d2e1bca0dfc587037d192e250843e8c8f0c54728878f0ed23152321c5ed091918ae0e1862b040518f6239842300ed18d60e1862b83fe0e84313c3110c011836101860103fd182e30e82670996139c07784088c030a141bb80748b7b0c4403a459d880a131a2bbc1a3034215da2a8c19d034215422bdc19d033e0d3409b457783ae00722bac1a3033a14722a6c19f03424ab228ec24b011513561ab813689371c84286446b87021afc1ca891e88bb1b2436583810bf21f5a228c4e90dce0a0c385444d8d9e1b24223c4ef0e15110e12681c68883186403b440f8dda1bcc55781c288030114008881510390f6e22f843a87b31c7c15343d7804a02ac267805d070605aa1e9c0310d32115a1e6c76b19790f162c4878c876f159c38c850c875f0c7c3c7420f8bd2230494d89290f920544198820e871b0e1436287d886bf165c190810c86bb0d7401f804313a90d7652f8041136d0c0e2c3859501e90ad635e92ec853f058407042778c36284a13ac2091a8e2a740f4426f8b2e1e3a129c48707f108c601481ff0746080210bc06100ba0a1c05e400b801633f2106c00b154107ce0058bf483e3002c2de41cb80162a3a0dfc00b07b105f600582768263002c68740ff80164bea041c00b25bd01de005864a80eb002c1ed404b86ba0ef41af40138e161c14141821703fd002e03a804b00161a641d78013107a1b8a03ac04b00161a643c88b8b176d004e025800b0d320f8403a92a680170f5c1e983cd078a01dc1d780130016380438d87191231002e025800b00ee194c0098b8b0cea2792009c01301fe0cb402580770ca6002c5c580831c2e19ac705408380ee194c025800b17161c6c60e81bf1ca5004e03b86530016012c5c580130262395c33a8ea50e36020a098c04b00ee194c0058b8b176a0ebc1eb83cd002604c40e5820d045904c602580770ca60ebc3fe800b0dda2e845c580750c8e190c102817d076610ac13a87bb02621caa0e5c0770ca61ff400586ed045e012c1c684bb17160ebc07f83cd078a079c430886711ce22a40e5845b07f61abc3db81f106ae2d143c98b3e83e3) (q (ReplayFast.packedGroup 6 0x3ec3688d3300d24aa459e45818b021b460188ba48b030f84699806925522d6207dc1490c0e0e4421b819d033e04ec0538da3008a361c07d8d3302fe213c46a81cf07a64a1c0f443d38062068c0ce8172839f176c3cb85ac81f7029c0ce819f027601146c381491b46019c0f4886111ce1abc04dc79701361a646d9409b833a067c09d8db307a20f2c1ea83c30f6a16043d84099814e06740cf813b008a361c0a48cc303260f2c1ea81a1039e33fc1168a61145a2d3c59d85dd0c0e0e441b386d11b2e1f1c3c883d30b5a34cc46b88d50132026c42589cd11b603ec0a747c7879618fc3ec8db30f2e2d52368c76302fe213c94d80cf029d073e6c38a45004a00ac69987631b2d01160228a57033a067c09d80a7039e1f1c0d183cb0c7e08140318cff0da200f45428a7711821e443cb87d9151123060ce819f0276029c1e5863f1b661a6c41946d1833a067c09d80a714ae068c0e787c713ee282c36881a3079618fc3c887970fb22832368c19d033e04ec05381cf0f8e295c0d1893b11820f2c31f8aac808b23040ce819f0276029c6d181cf1b2e1f1c0a481a3252233fc3688db316861ed435788eb1042493421d8045092e068c0ce8069156b34cc017808c8da306740cf813b014e295c0e787c7079618fc3c887d9156a1b4463b879919092ad63688c1a955b36cc34d8b4312021f6a368c6d10f261e5460b4a57833e192431f81cf0922068c94848c1833a067c09d80a7039e1f1c6cb8da307a2068c1e586490c7e0f541e188c10e2e1c3c38c87d91b6636ac26b87b70b422ab463b48c1833a067c09d80a707a20f2c1ea83c31182160638f871d0b0123060ce819f0276029c6d781cf0f8e368c32283d103460f2c324863f0fb236cc4608dab0f161edc52b8c85155b4a442484a57833a067c09d80a71b461edc52b87990eb230da52bc19d033e04ec0538da30f6e1d6465948c18786029c0ce819f02760f2c1e883d50d3b1c4c38a8580839f1a740e748118196135a3f5c66f1b5d1a7634e87eb13d206740cf813b014e12d412687ef9b2619e46c147c78346067c9488b108eff128411c859e8b03135c0658d8a82eb082c24a4149833a067c09d80a71b4605d42c0812f02911d0e3e387428b0306740cf813b014e36cc2c0877f0f8f1e5c3ca8ae48eff06740cf813b014e36cc2c0874390222afa2c0c19d033e04ec0538db30c7e0f2c3ec8ae315861e64578442f89ae16846cb4145845e068c0ce8497028905d61ea8649033a18fc1e581750fb2029c0cf813b1b664bb45608adf0f2e2ba21b7c0d51abd073e053819d033e04ec6d386671b3d05de0318cfe82eb05d4053819d033e04ec31b81a30796192431f83d5025e20cc3d687090d321a6c3da8ac115b2361c2658177156a022c0f28025045a2ab20bbcd971b46068c0cf808702ee116c02e8b1082ef10ec94188b282eb029c0ce819f02760f2c324863f07aa0f0c24b812f10661c246d386990d362b7c57586e51b2e2ad421c826302ea2b420a2c091028905d6248802513c905ce117808a8293369c37b8d9e828b01ac69940fd8ef2367a053c0fd0246029a07ec0a7033a067c07e811914a504be1e5863f0d2620ca07ec11f014f295c32483d50b02068452b8a33025e30ac2c1830d0f8e067c53c81a313fa067455f819304f6138c05380fd06d60dbc0a2814917aa2cfc99c8007034a2bfa053c1a11466068c4fe819d157e05cc1cd8397014e2e4c5f68005000e238c57f40fd82ea138c13d88930776051c62980fc82eb09ec0bb817507761dfc6298ae0825f1f1c52b81a11466067c0d189fd033a2afc0e78645168e10bc184830515fe2f5459a8c290242138c30883af034228cc0cf8a79033a2afc0c987250e861cf4613812f0bc615f43f747c794ae19241ea87f70b034bb4614442f94ae2d345a38b49034228cc0cf8a79034627f40ce8abf039e19141e8819307764b9462988c10b022bfc003842f184e1f1c3c7458194ae2d345a38b49039e16025a6c19d157e067c1cf8120968f067c52b8a79033a2afc1e5863f06d60dcc5ea8b47025d16060d08a33033e29e40ce8abf0c8a064c1dd92e518a623041d787c7184e15f406a80fc8287314c3bf858102851f1e392873b025e17a43e34b49834627f413d8b3518512a8e322819d06120c145518ab90e860eba5a0c64507a2067449a89270fd21d5c3c587250e762d021c9c19d033e0e4c0904b478e7a1f6a5a2c64507a21e325a1c69b0f612d063e38ae2828700242708101028602a252bc117033a067c08ec11d14ad2b863aa814301f92a5654a811315c12cde08985e915c528a60ce819f034228a40898a24966b19241ea92ec839f06740cf81210c7e0f2c3c887d91642073c0ce8abf033e044453c4b2786022e9c0c04b21833a067c3cc8795046d073e0ce819f0f26073c5614b198c6e1924017803709952c466cb8cff08ca368a152c2f10e360a9c38d82f10d260a943b893290eee0c6c58c89250f520d143098b110e8219641f083e30b9e071c31f824700e92c66178871b0ee21cf4588c2f10e361af2492c2f10e360aaa152c339124a0e041524b0d919a01da582c33505512c0e33986790cda4702426cad31099037618c80dd15f716440864af98be205b2370c69d0dc12bbe14380be8a6314c429b807695db0bec39c4ad38812139c9814aaf8e1e) (ReplayFast.packedGroup 6 0x6740cf813b1b4e00340bb81e703ca1b745b486b7195d05de0ce819f027600343478d97034610f421f845b0db632bc54986b7007e05da0f3c1e307aa0f0c45e880503d2079c12f82f10555079e102800d033a067c09d81a3178229bc35a803d02ed073e006819d033e04ec6178c2912ea1964347868b1b2e369c36e86db24e105ee1e883cb07aa0f0c1f083e3085d0546000808c815309ec27188b0813306740cf813b0152362c04c82c30551052613d84e30b062ef2054c19d033e04ec6d98099001a0f441e583d5078602a4097c3e10d1e27b207dc68f005611ec22b40a99b2e168426b804d014f030c6af409b840a068c0cf806319fe010401e8a76813306740cf813b0e2a1c4c6c583c3079606740cf813b07a20f544084045833a067c09d8db303460f2c31f809902e61f5c02287370e2a026c6c54045833a067c09d8db30132011404d82a91b15026e0d1819d033e068419689c3135226d450089ef0c0e17741cf80d306d60ac2022c3cb0c7e06740cf813b1b66068c04c81730fae06841ca80451b160cb44d489b513f603541688d5e808b00341e5863f033a067c09d8db3034602640b987d70cb60f441ea83c3008a135c2d08d9707c21a3c32c4099833a067c09d8db303460f2c31f81a1137626ac4fe8a1b065a1e546c58a190fae1c541548395058a0dbc50a404585520e54287400d833a067c09d81a3079618fc053800d02f619240cf80990346026c102805b0056009431b80a9039e067c04d82050132068c0ce813b014e01146c3805b0056365c031845b087622d493f80251a6600344fc81e500e502a60ce819f0276029c04c809b040a068c02d80251a6600ac6cb84a1025e369a04dc099007600340a4819d033e04ec0538da3034602a422d8a450056365c231809b137627f407d83670722079c0a88a111082183c393409b879600340d1863f01361e443ec81728137029c0ce819f02760264054845b148a00ac6cb84391b46118c01d800d0292068c6d981e71372026c4fc41e78152026422d8a450056009431b8649039f04bc265409b8722181c04d40a987960034053819d033e04ec0d1863f015205ee3ec8db301f605ce0b987970f2628020b9c9ff0f32288a0a2c6490c7e0f841ee848a81f7029c0ce819f027636cc31f83cb0fb200340d189fd14321e5450d40a981520034053819d033e04ec0228d8703460f2c324863f07aa04bc4198a1b0e12369c34c8145142d02a604c8045007600340ce819f0276029c6c38149015203ea0a2c82d1b2d03ee0d1819f136a1e446d181eb10c2239c07d83730d5d03ee0d1819f136a17740d089a90c0e191431f81511082234c2d584fb0196362c2a68d5f01a603544f789fb0586150a054c3cb014e06740cf813b0c7e02a46cb8699106502a6054800d014e06740cf813b008a361c0d1864907aa04bc3848da7137a20b44df40a982920e4430380990076029c2ee809b86ce22b204cc00d014e06740cf813b008a361c6d181a30796192431f83d519fe08b4104809909222c444eb4099833a067c09d80a7001a01141ea83cb045a368c6c38cff0412068c4e989dd01321e444d883670bba052430383910342269c1e884370d3216b446b888510960ccc0a78291019a034c06a89d113b61d1c169409983460f2c31f87d91b661e5c4ef400d814e06740cf813b008a368c0d181a1001a026c6cb80fb005602a467f8cd508ce02646c740fb88b60f2c31f84570d321f646d98a451b0e368c0d1819f07960f5467f822d007e082415b8a630f262992054c02b006233fc04b8d328137116c6d1845f1b1e19941fc809b1b3e02a43348dae815319143248433013f15bc595400d833a067c09d80a71b4601146c381490346192431f81a1001a08141048cff00c6016c012802b1a66365c95e806700d206c421d88b510b2027c6cf80f10cd20bec6d7409f839206740d0899f1b05026e0d181a1013315dc20d87ee801b029c0ce819f027601146c381491b46192431f8099001a365c2488763007634cc0128d870ec634cc0d1819d013610f445e880502e607a204dcd87013e1d8c303809b0d59027e47588ed249a201421d814503d1026e3aa8829093205ea006c099033a067c09d80a71b4601146c381491986068c0c983cb07aa10dc07d822d007601443c28d8f001a335404d8607015234cc033809f03d221a4430934911ce0fbc1f584ff0d5e17842bc85a8815310dc03283d3138e364c352889b10ca23840f386af0d5a073c3aa86ff11ad026e053819d033e04ec0068cd51b46068c02283d5079603ec11687851b1e0264028803b1b0e05243228649013634cc4e38d93136e10b43528a7f1136238435786ad0bd2128c1b38c0c8137067c0d0806703d221a49a483ef07d6144c00480e3144a03446af400d833a067c09d80a71b4601141ea83cb01f608b404c80510076361c0a483c3000a15dc6c185811a6609740338b7910c2239c35786ad04f6138c054809b14de2e4c1b485e90019026e0ce819f0276029c6d180451b0e0f541e580fb045a15dc6c1809900a216046998b7910c2239c35780050076052404d83988b03067c0d187850c8a19240d089c708561d6a1cccd831b0e067c1ea83c31a660974033928114d221842ee88e70d5e1ab41b9827b09c605441cc80a881f70f8404c819d033e04ec05381490b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24555819d033e04ec04c4009833a067c09d8009013336bc3348d9e801306740cf813b0012361c04c80d5049a065a06ac00d033a067c09d80091b0e1a446d380d501ae2c6410e820081af06740cf813b001a00246c3891d19fe36cc0d189e91b2e035c2508ab481af00340d1819f1422322460f8a8d0f2a00f401f8c8716b21b1463240d5833a067c09d80d51a6606740cf813b0012361c00686911b4e035c3398d8281ab06740cf813b1b6605ec1e18099001a00246c3891d19fe1a440d183cb0c7e0f540328265155e1f5c0b980970aee3352069c7190ace144204dc1a3033a2b5c5088067175502660ce819f027600246c3800d008b1a4410e81fc8013026c0ce819f0276002404c80d31b6619141e883cb0c7e1f5c6d580451b5e1e2c6cf877918d632d2069c1a3033a00044ad8969127e022c07e404581a61d5c0ce819f027636ac1e5863f0fae02646d98009001a1a2c3698cc30c8a0f440a4804504da1e3c06a819d0326068455f8a33185a30bc615839f0c221ee494f830d06c505260ce819f027600343458b9301ab0cb46c5871b13d902661e5863f01321f5c02280d3001206740cf813b01aa36ca07ec0671a65035636980d5033a067c09d8dab198619141e880fd0f1e09b40ce8193034205dc19483250f2e29345788cbf0c0e019c0a4817e82ef09b40ce819303422b1451b8c3b1872181c033839b02fe1ee40a4c30d174d03560ce819f027636ac32283d10f3218143c981f915860e74033817f10aa24cc94f87570f16079a069c009033a067c09d8db3079618fc022809b0fae034c06a814903f21e6407e41499b4e18dc1e881a3033a0f2c32483d5078608e4699809107a6365c26285a109ae1c642b1851081ab06740cf813b1b4e36bc3ee80d501fb07e43cb8bce81ab06740cf813b1b4e18dc1e881a3079619241ea83c3047234cc04883d31b2e13142d087c509ad034e0ce819f0276369c3f5819d033e04ec6d58da70c920f540698d8b065a07e461786dd0e1630a2069c19d033e04ec6d3871b01a62f0c11a82ab05e2360a069c19d033e04ec6d380d304721ffa069c19d033e04ec6d387e30fca330c0c981a101a607e455f8a33185a09b411a87b9164e360c1788bec81a706740cf813b1b4e1e545e08235124a360a004c1e3033a067c09d8db3079618fc1ea83c301361f5c004814901fa1e6406a8da704c61f7403280d281ab0f2c31f809b0fae05240ce819f027636cc00480fd0f321e5432283d101aa1e3c65940d58da60f2c31f809b0fae05240ce819f027636cc022800901fa1e640d0879514820c941948cc3001a1a840c9830d02ee32bc13d84e3252e03520bbc19d079618fc04d87d70292067c09d8db3008a002407e87990f2a2b8c6d586e7190e367c034877901a7034c6d740fd833a067c09d8dab03c619141e881771b5e1e2c0e7879701fa32d20e7c19d033e04ec6d780fd197d05de006871b039e24944d283d5078605da0e7c71b001a0f541e18797133a0aac17881778152097a0a4c009033a067c09d8db30136078c00683d5078607940bb81491b5619141e88daf0f1603f461c4177833a067c09d8db3013636ac1e5863f0fae19141e881cf1b5e1e2c0f3879302ed079e0ce819f027603f461b41cf833a067c09d8db303ca00240f1800d07aa0f0c0a4c149124a097a0a4c71b01531a2c4f64009879618fc04d87d7008a06740cf813b1b6600240ce819f0276362c1968dab045e19141e88daf0f1602a461d8c3903da1ca443388790ebe0a62054c19d033e04ec6d78d8b065a330c1e883c30fba369c0548d3304b2360c17e82d7100102a63ef87dd001a1a840ce8193033e06840bb879314f628d45618c370bba01a42c18c2301521b9c6194009833a067c09d8db31b160cb40f2809b1b560f2c31f87d7008a08bc0f183d5078606843ab81cf1b4e098c12f8065036e079c00486050f261f9453d8a35158605fc2ee81ed109e2144433929b110221e40a48299019e0abc0a7414986020b72004cdab198619140ce8193033e0f540d08ac514fa28dc61d86070bba1ee42bb8cd5000e00245838c15037a1dec1d78bf1186a30e41cb814883cf034c61741e5833a067c09d817b12e9073e006819d033e04ec3458d8b13da0f441e583d507861c6440841979b0619b46cf4151834606740a840d38eae078c0ce819f027636cc1e5863f07aa0f0c0d0809b0fae034c194832d0f2a362c5208ae30c2205fc4288855110224cc94f86d304be06dc1788bfd06020b6a069c19d033e04ec6d5875707a20f2c1ea83c303422afc53c8a33185a0e7c30885e90f7205fc4278855253624cc0a7929f019a034c3698bd504be249416941778eb230aa04dc19d033e04ec1e883cb07aa0f0c34e809a81ab09ec37d409b8132003432d8045033a067c09d80d512ea073c32c86b10d66026c59f40d58132003432d8045033a067c09d8db3079606841968d8b032e1e540bb868b0cb225144a7899b05520b141ca8d5f01aa264a0bbc19d033e04ec1968d8b032e003432d864907aa1c2c0bb4197801a196c392819d033e04ec66186a10342290c4ce8a990cb2079465b819701a60b0c5f041e5801a06740cf813b03461ad435b8c7900c60adc67f4177833a067c09d8da7039e0cb46c586370c921e543ee8daf02ee19641f083df1332131436d898c82ef) (ReplayFast.packedGroup 6 0x49cc13e820c8feb15bc40540998fea0262438c64f0ade1dca312c2e30c4921be94586ac89131204244486d886a101a1edcd6d07b5216e25f84b100ed03ee2e580fa90ab15a4428c4bd2605213e2e584569097212c339866d23bd212e85c86672175210e8258667209920de877866721d91e763ce8046906b20d43368667203920d68338673203120ce419866d0cce4242419d1650ce64232418cf890cce3e2a3adc75b07dd20b61c287aa9053202c26082590e722a0493c8019080d208e2ac84290811204e88d867320f5129e1d3825c85330a6425348118cce19b4857480f8ab21022253c899096e129a18ac3150f1d203633c866b21a1202633590cc90031f6c3d547f38cbe1fca3ffc66323c11fde33190688fe7198c8ff47ef8cbe47723f5c20903d51fa65f280468fcb199489847e3845e12a23f0c01d0762008a3efc65f0cca46523eec6651f051f26126811e8f8f07840d647bd8ce219ac8f644598b9611623dcc6790ce2433a3cad101208a0cac89c47938cf219ac84f478b8cca46623c2c0ab00b51de6335908c8c6b1934417424b849618d448b476b869e08023afc62f0c7613123adca1d11351d6614080748eab1934411931a8e8f3fe43338ffa8e8b19c433590088e87193c582473d80b6017c2fd816a8e7708541004489891201da27fc7350cee13fa39acf5d0cd23d92394c15501c51c9e31d85f3042d1c261cc8f5a8dff193c326834105560e9c10146fb866a0df410046dd80b62b2403046db833e068c02d469d86fe0df434e83c906fe0df405e805a8d8716142a4447b8f6e1e6a1cfc39f08f63d5a35dc3a700151ade33c8f8682c712240b180608d6b0bdc12b81c68d67190424582168d3b0184278805a8d030e8403a467f874218aa31ec64f0aa62334286444188b22a94220462b8746071a313c62f0c621522312c1db03891886327850e8c3f193c32686eb0d761ea2307c64f0a19182602e838300bd181e303866f0cd23e7a303cfa30cce3e9a302c4af0e021bc22ebc1a1033e03822eacf730cd23dea2d6c2fb038916a614080bc8b033db433a8f7a8afb15f47c786691f1115f633a866b1f4515ee33886751f4d15d67a186751e9515767b986671eed155e2d1843c8a9f0bec2b78776875f193c17d82d7038a1dc42ae83ae8a8f0bc415345458a8a3d843338f5c8a8b19cc3368f9e8a3b17ac2f9845689ff19b47d144e38aae143226ec6751ec9135e25a8455094f202422c44a38c8e12662c7850c892317ac03b447b8cda3e22231c34d055110e62a386390a8910be1a987b287a719b47c943cd8f6e1aba1ddc66b1f410e7e33c866b1eb90e762d09248873712d45ca439981963d4a1cbc5d100110e5610a824303fd066633288a68133066404c43938cca1cd20cac195106107ce01381f282f7197c0bd438d83ae216a1b9c86f0aee21b21b7c6630c4d0db6332880e86d30f74409436787461f821b1c4210c790cce31581c68653203422a414389ca050a192c311120d0c3634992c0860f198c54543058cc214f497142dd805e15d216dc02f0a390b5e38b8776856f1c5c3b742b589e60ad2159c24d0d0102561a68094856300cc96a42af8cee2eb207ec65f01f90a6601889c684e7197c48c426f806615ea129c593075d08de190826e84230f7441b420f8b120f320fcc65d04a5079e019874483cb17e41c641cf8b2a32420cbc66507f1064e38a8d8482f708740da4177882e0fb20b9c1c5038e07540e9884282970e142fa87d882930f7c32c414792460a9a0a1c63b0c82139c1fc83f70cc2150a091c5d70c5e1752090c247038d047e17d81c6823b1c6c17982a6822709f412e41118b1e1e3a07ec22b0361035613f83a7037a0972006c54f05ba21fc41a400980120034091800d00120464004800d033a067c08f8a528133160c186937a801b067c0068a790012067408e400d8012044406a800d07260262006c1a3033a00240888113139600340cf87f70fe603f457186bf0d822b3c031803f198103560d1819d0012044408989cb04f603f4006819f04e61ef43618acf007e1b0406a87ad0e8608ac6954099833a0024088811306ce28a40c9819f079618fc0a186210c4a15f42c18adb01322a8c09089cd16821e44590873b0fad050e0ce80090222044c514800d0d42067c0a18301061a0c1455d8099157204840a380d5166e2c84183891b056605243048add0ed62d120a4c7e90eae2d120a3c00d0c8a0f2c31f836d0e7a2aac3eb41438346067400481110226272c1b38a290c8a064c0cf8649111e273497283bb10e22fdc4938c5302862b2c0a5814902e6224c2f381470bc619fc0808adb000a4aea0b9c0090222044c0ce8acb06ce0034350861f02ee1bec07e81730346067400481110226272c1b3800d0d42067c36087bd007a08420bbc065033a002408881130c6e067c32486d3094e2b5c266840515ba18240904149832604441b392e502962734493888f1996068c0ce80090226272c00686a1033e0524052861f007a00fc3de867f0d8a05ce06a87430f91052e0d1819d0012044408989cb06ce0034350819f09ba138c33f80fd0d7e1b0c06a87bd007a083a0a4c88f1126332c0a580a4822300240ce8111157d03f60ce819f1526044c56f40d78d162aba04cc009013230aa06ac009033a067c11b4099833a067c54a4009801a)) (q (ReplayFast.packedGroup 6 0x241508add06b5136e26d854d15912b8626d854d07aa0f0c369825f034606740458ac99a5e1f145644adf845a2b7634689ec8c9718dc31f802715b9168e1e583d513da1964116866514b5136e31b86490da6019426583d50786097c0ce81a10f8a03c41b284db0c962b7c04d85a306a219cc6e28dc90b42377a2d1c6731b8a37242d18d8295bf18dc31f85cf06a21732325c6370c7e002446c85cc89b728bc10281a30342069400e84db03d221a4926829b0ce600246e285990c9528be1e883cb07aa0f0c51744db8c6e1924369806509960f541e1825f07a20f2c6f78cd92562128411d84da945f08e411d92b089b7068c0d08a2f13ce001c579409b8346067426d809a893b12742508d4095bb173c565482b905607a215acde7040a07ac434924d1a7e0f541e1843f092e128424f85511c7238a408984070de20ad432c4adb8c6e06740cf863f027204dc1a985cc929f0d544a74ad98c8a18dc0ce81a107be0f8c07880f305f615c256bcd5f018a366a568c0c91c21288e38b8a22942719e45094ac9818a3522447c3e10c6e18fc4f6888f0e421742218c1a3033a10c2558c4bb04bd278e16885d6938b00243228637033a0f2c32483c31591029e4e280c7014d27166b280c11b1505160a280028dcb19140cf863f0342175c07182d10a7d10b64e2892907aa192497683e50c8a10b456886e50896352c2528e4e925324a467284131c9d1b9632483e50c8a10b449486f708962e7c3728c5c938b192431b84cd07ca191421681a3033a39646768d53082610c6558843113c601b44e24431834606742184ad18c9218dc26683e50c8a10b46a78ce91caa3a7c20984a508952b3e31b81a3033a1924045808d04b21312565c6450c6e06741e58649078600240f98354959307cc1ad4ac5958a354c69b8235093a167a562c49f0efe167c1198dd48a6b041c29a80e2890b2b0c2428a6700ed2b0e299853900ed2b0638d82a6957f0c7c55dc28503c12ae60ea81c48d0b217c0da81d30d092ad6108878c955f2aac0e383ab00e92ab623092468933217c30081b4878b1e341e284989557071413f81c69547162c2c8850c8a8f1c6c2a34a998b0e484a54ac28b017d2a4e013802b0ba52a361d480f495170e043eb45f989ca123424785f90d910ce619c88d8950b2a148de85a720912a162d185a120a129fe32f81b08eb30e9c3ac412d825a000a53ec665036104ae2fe812b02d929ee0958d3489ef17f43ed428f89ee0a3a53cc3e300051cee32a873a94ef00a410d81fa94df07740d84a2d8e2a0b0c5164a69850a334a340c30f0d011dae345870308b91d0e1228af48d770c3c3b586bb25411bee32680290df61d0a532c25710f921be43781e894c7038407285f702d90afe17882be94831c5415442519482023c0d981b505c20bac300424384a2090a305c60b0c3a32940e34a61961a133249dc93b2196405c2d390b6927724ec2d285a1202924ee49d902094af1c8428744418a3a11023fec6910ff9294e2b382f301ed2936521909d214614647e04a4394863f347e24a438a36145c8634a3584320af451a82009467074c5194a418e420a9a51bc2bd066a0a8a51ac653055124d606c816a90ef21dc49a428f851e02ea519c23f038528b61b782a8945312f43754a258ab6043407843858d961b1c1c285f50fad11062c2844094471a4c3d44a1d8bd616143098076941b28349714a1b8cd641ea50cc4610879285e27986c6942b0d5c1d28138941b0ff40df850e941718642654705a5c60fe42c28704913f227c4754a01826e185c09e49ff82b2038a4fec0cb20e527ee87e823b20e927e611982392189277e13e89de93a7198c88e47f182aa1b7222bc03508ad0836331820c832b1fc40ca4917836e274a43cc3e110f122d61f08916911f0f8445a47478052223a3a2c7450e8d0e361e7838c936f19e44db48118cd620423dcc66b0f711cee014873a93df1c642a3476b8d361daa1cac0290729213e01a884e88b300d422c49e98342067c0718d6093bf04fc1d5826493bb055409b49ab87be48c241fc83f0dd9090e1218074910b221454089ab05bb0a34386424b8e221a3432d8148805f0b74017824a93b7196c97b49d38cda204a4e8c21d0f952736333907e939712d4981483d805220f24e3c02f0401270e25b9302853300c414c49bf8f9a4b2a427c699109d116634c8458937b06cc0da81d5115d26ee2d0845f0afd26de3398677239926d68d58673214d0206040802093630a2c05e44578d1e115a4d5c4c11016096441484070b0e181421a49a984663e5a4d3c7d30e9d267e3e687a8933b1f343a9499b915a4abc03a49018d3224024ccc4611df5253e2e780088b6f1a741694457895612cc03b84790b6e115a4a2c6730cce3f1a1cbc3c30c7e0f2c1ac83969277168c85f493388ba06d2493c66f2121249633390c09237246c339866f203d246e8388677203924663da879a915b086458943338aee22b216cc24d0d2e0cca0c0c18105b224d248bc6992581241e24b8b9491b7086c0da48d78e3e1fb246ac67723e123063a8814b82961d3245ac699254d22c638f92be915b1da493981d7076607140d9827d074e248c03a48a789da224244cc9230015224e34d8900911f1a5c41e4885898209643784881859e06d226bc69509ad21fe22f8bda90f31a6493a420d8766) (q (ReplayFast.packedGroup 6 0x1441e5863f07aa193432786510cbe168c116875506550546028823b02320544570842d00a208ec225871909b6000a225cae100a208ec31b819d033e18fc57185cd0e36136c09c442d8c6e06740cf863f00020f8c2e6813882a32b64186405187aa0f0c31b8649055a13140a88263023208ec2bb8645038e070c219870b05e2069c26a86df0cb210b44988051032e14142188d451aa6127422546df8c920f54385864508660f74282897712c625f421886df1aa510b608c857704760ab431b8649098a05441ea83c304c6071c17881c3034e135400186450c9210cc1ea83c304c6000432c8add00a2065c2828431085a34fa0a8c23b034606741e583d5011a0544016802515c208b4314c71715b90ab611d83cb07aa0f0c1ef88a509aa0ab41aa88dd06ad0ab615686290476229426a83df079618fc1ea80a9045a4974570869314622002156c6370c92046411d86290ac64c0c26588a509aa15dc322884d055a1cc457046298476229426a83df07960f54571862911bb2b741168a3d14b5135638c871715c50ab633288a50c6e192468c84d509b6132a11dc11904760ab4570802d0aa224c2156c2ad0e3a0f8c11d83cb07aa23740128ade91bb0ab438e811904761cc456742ad84762294314802d055922962a88118800f068c0d08b091472001c501473187960f541ef923115bd1ae631b819d033e18fc57085cd005a04e211dc1190aa208ea282c6b9125238a211dc23b055b046456c8002847708ec15680cb08073a2c3348e7c855b0464156823b0aee191431b86490f8a131c21984030a0a198c64e864a8a0b19142bb86490f8a10cc325866525c614b433292e30342067428280f28c97191432484330d7210c43358d4a8a0b0004322863f0a9214140cb80510cb1100e32286490866350421889291c521994971852d018635a2156c40304760ab46f587c5019637ca156c22f040a07a41ea83c304c608ec0ce81a1125e035407982ad0c960f441e581ab05a6136c388871315c5136e00084da855b218446e8001033e06844f185d701c60ab40d5851301961cc428284da8e633a2c74387311cf9192e0d9885f0cbe296c0534403845e04642bb8205033a0684079854b0cea39d46798dff1ab2127c0f4859f10c6116c4528403081a104c0cb8e3e8477388c3348e14823308ec08c800107a206741e583d50786068407880f305fa159c484864b15be2b8a3bfc67714b9136e3bf8658847708ec2a683d107960f541e184db15ce372226dc23b0a9a136c33c8e49018a35a249bc2f301e121b66b480c11b251ae64948e33082a337215acdc51b6e37440508dda80a30f2c1ea80510d7208b211dc1190e4208ec15a877f800218dc1e5863f07aa02a4349822d06572a4c4e242b589b6284c6ea86711b8108ee390854d0232000426d86450c6e0f2c324863f07aa0f0c4f68659045a199433181ab034e48c497685490552275408984c70a1e0c8c3778599085a0ad4716411989b6191431b81a3033a068411d811901162794374832b01e203cc179857107c61dfa195c23b0346067408c808b13ca1ba424b822f0656136c1e8819f07960f541e1893110da18a409b81390646166493889a292632b8426a8ae290db0f8c38e85a28eff1c842d1411982320cae6e284db0cf2391208cc77f09b618dc32484c70786044c08c832b08b6291467c8461147634fa195c4db0786044c31b8649098e1dfc08c8205126216642bf8323126e34cc195886d1a7924de0ce819f026d24c60ce819f027200241e583c306aa34cc436c54d018234ba08cc205034621b424f8dc10466046449b800282332de4434924d0466127c0ce819f00d2294408c843d08b600fc5228d10823316640ce819f023204e46c9486d840a06740cf8931129e26b4955859f064608cc08b886c935b253c22d8a45007e34443358d1a929f06740cf8a6d00ce2952498c1a313ce08cc5048dc090db04dc6c1477f89b626b211dc4db135a21b411586370c92136c26289e507aa0f0c12f82050346067c11d877f126239646ea8d531a42127c119894e92631dfc1ea83c304be068c0cf849d126234dc67c8235129f29b401f89e692630f541e1825f0346067c5178a6d13ce00fc4988d02847718dc32484c51c8a37147368d45094a08ec4b2800290db18dc32484db098a27941ea82050346067c1e5822d00ba116c4d6877f1c8a19e46e2477f958a35043bf8e5889b7068c0ce83cb07aa0f0c564822d09b600944a78a4889b70f0c0898aeb0a9a2b9457084db10da2ba41ef88d690db0f2c1ea8ac9045a2bac5728ae10e3e19243268d3110d92bae5728ae107be18a438e8aeb0d2619640d585d7014d2bae57284db15d52b265728ae107be2b24314871d15b92bae70e80c71b4d2b265728ac895d335dc0608da695c318dc1e5863f07862b82572c3650a9a136c0ce83cb07aa06843e280f111f208b45728d77018a3a0a572c65f07be18dc31f88d701521734150800894b70f2c1ea822d004e296a571c637079618fc1e183570b9a00224a7c1a3033a130404644db89b60d92314c637079618fc1e1894e89ab06740cf83cb078618a426a486d87be191431b81a30c92068432c85a30cca069c012801d099621b2570c35b0ba6002226dcae109b600b41ea83cb004a08b4564c3df0c6e06741e5863f078606843e280f10b9e) (ReplayFast.packedGroup 6 0x1f141378ad70012001c3e2826f01820cac6b7403d800e1544504400780120dc400480070346067c01e8d0900521b6c02e8221028900f60038009033a068401e8d8b006601b456d403d807a18dc31f810f013e173a01ec007001210b46c5803d0f8a2b4201ec1a1033a001c01f8dbb0346002416d8d3d01e20bec2168d8b1c1a18dc3248e09055a131c24f803d012e336c053839711e6281a01fc007036e054201ec1a3033a067c4dc89c9022a2842004c119007e00240038645034606740cf83cb0c9218fc1e181f3007a15442bb83551c1a2b2c66d8e051a1204e4016848d08c234f404b84351c2a105c501403d83e60464028803f001219140d1819d033e192431f83d50786068410580f1140e03cc54c88f502ea10ac001854d00860a6c3e281b5257a197c33180630476019401c825d06a2026c01e80411a56168468b423b834606741ea83c30806024435c825f0da61dfc15a420b833a067c01f820b027208ea105c11900a200fc00483d1033a0f540d08001041603c414d87c68477046402883d107aa1f1c1e5803f00120f0c1aa819d03422682105c119007e0024003863703460f2c32483d50786378c1aa8e0d159636ec1b28cdb261e34242638e091a7a097424f8233012e279a0f9c11900a219940da81b107ba00fc0048007033a0f2c1e181a101e20a6c1aa8e15261e03540ba811f0cd2388a0bac0071b7605461b286791c1104660f98551007e00240ce81a101e20a6c5d2802b02320f441e583d503c2240a08cc03f00120f0c1e58ba5006a0d6c34c817508a607cc0ce81a101e604641f086370c92281c20284cd02a2235a0bac03f00120f0c1e58ba5006a0d6c0f9819d034203c401582a101e6010c1f086450c6e19240ba8a07041615c421583f114ad082e0d186490c7e068420d8add092905d65d28445007e00241e183cb006a0d6c0f9819d034203c414d85d700560a8402185510d3206740d080f30416192431f899f02e9082e1e883d503c2217c32286370c9218fc2a484350a1e101c2b841f3807e00240ce819f07960f0c1aa849d0271046601f8009034606740cf83cb07aa0f0c018808b011a12ec12f85510272245201fc1a3033a0f541e181f30aa2082c01f803101162ac4046403f83e6154401f819d14a61f1408c823a807f082c1f0935906ba00fa201cd49018a34ba1aec20b07960f54116868f0cbe07cc439888e865703140648d5e807f07cc1ea83c30aa2097410583e110e6000c224844f007e35240648d32807f00f468b80c919fd00f60d1819d033e00fc26f832b165a00f4535432b80ce01ac566420b83e615442cc8637033a067c31f83d507860684028820b0b9e173498c9329005a009c17980f304ba152c19584030a2610c433b8e8b1ab2349c1ae88b9119214021aec59906b910c61ea83c304ba372469b8d030a02231c45b835c88071dfc6e480c513d10d7621e843f092e00fa195ce750cee3712105c7c5033a07cc5298551041604646e0420b8f8a06745298679041508ee6e0820b8cee397a0f9c19d034207cc036c06d01e507ce00381f304760cac70283dd1c1a01446f18599034606740cf8649034238445718665261e06d496b8d09086210f445c88c906ba2a8410581790a2614042a580f284171a341e8819f079606841f880e304160b4a1aec66507ba068c2018e1904120d744eb44318cca0f7422d84651c32100e34686cf0f3e27b21fdc65d0d9d0d762cc843d117a20140f488b324be068c0ce81a11a7a2acc3b18cdb00d62a9c20d83fb155108ee2e385cb04750cae003819d034203cc195806d800e1f142b3806d1c110cae1f28e110dca03146b241f3800e362c568809f800e1f14704819d034203cc2b3806d8cea388a003c1a1033a027c07980070f8a01b43348e4e800f027c003819d033e068407985670a06038c19541198cea19e46ed4007813e112c3e286450c9210ac50383cb00120a441e1800706aa0dc404f87c508961414324864508560f2c00482910786001c1aa835917fe159c08c83e30c6e131c58e84310cea356208cc29107a2068c0ce83c303420b6c6854007833a067c04f8139034606843e2844b052203cc479801f0a9600cc2018513006a014432486370c8a07cc01684d50c7e19242468637098e141408c8d3f19a2351467c8461000d046631f8649091a0f440d1819f07960f541e1811906ba3434689849f114513560ce819f013e04e40d181a10f8a112c07888f3003e00cc01a86370c9200b426380d50c9512761e583c3006a00dc1aa444b813e0e5c0d0819d01e6159c195442d833a067c019813888070f2c1e180090a1e1c741ab4397833e068429680e28657030c33a8d7c82a3191432486650855027e04f83ff055a281404f83ff01960542156c6450c6e06740d0923c813f032c724809f080508ee11d819d033e0f2c1e18ae306ae00d409b423b8c6e0e5a0a8cdc90cf23922036c7c50ace397a021c19d034224da020c63f07961f640288def1b8a39a47388e791a2608cc10487b7166500fe0d1819d02a200fc0208043138201b44e74041834606740cf89b300da26ba01fc19d033e0104034803f149d05460a8803f129d05460d1819f13b2010c4dc4119834606745018ac700d230f2028c11904760ab402881510e722a0456782f1034e135426d415182a20ab431b8649098e)))) (q (q (ReplayFast.packedGroup 6 0x103405a88f5220a4ba43349118816b00ec25787e10cda42a47fb81d7016912be20b840d25d229c425486690cda08bc76f92732191110633589031146153c328864f0c9a030c0658fff234a475c4f688f9188a4c3c8ea8f290066119c888820908820fac2068417080e3b6c2578915820602e400f44418cc6032c44d8865088207ac19691da9207032c48186670ce246ca481c8a30a9e032c48149098ade0bec07a82370ee5240e32886670cde474c8f892f30ade3cb42308bda8fc3104420b8ed4888319a433691d9075e42da05dc64f0b8e110428840b583861944081930f003a1f8405a80ba91fb471c33491d0919319ac46441118c9e159c08883b68a9f193c065866511fa462c33591790cd219b48c8854f213923f633281a311fa45ec334866d23060cac84c48fd8cd619d43c9832b233508fe11f807491eb00cc62248f38ace15948d748dda49a328a46bc67520d505a60b480e2919319d480548c7825a038a461c66923951106327864d0b8e00d4220850e915f15bc33491f6914b15bc3348f32914700d46224899a00219ac7fa40ef81de2344529488f85522a1c00544638e3e00cc994845708c521de146831100e921b634986ec82df0ef406d816f25e605aa34cc587080a1a6242dd29f10ee08f241ec3bd0792098a40cd2f504fa0ef413140bb850202ea400c6150995188629383fd0a4e18823ecc62107e91f16229864d07f9135626a81928ef71c4c297850c87230a343bd417f872205fa3ccc5650a151e5e30b81908eff04dc09d80350b991d8e08680770626186407b425389da01da0cfc4f1033d027627682530f1a1c3c04e87528eb33d6c4fc90788e8f071c1d58923038a03c407b858b0582075c086473f86ea0e8c03a462b836a06cc151862b05591cc638d8d5c8e57032c064902e8e0b070c0e2885f14fa12761d3849c8dcb00cc16c46df8196032481c46db87fa4dbc31a46bb8a4601da35cc20912261e5c0f5469989ce10ca105c69508ee082a28ec4eb152912de1e483bd040207ec34b826488372a942b2836d096e12cc285851d08351a160c180f08d0315ac03b464b9d6a03147634415882a3b0476184111d9110563958415082e44aa324c61b0ae119162b593028c7f451c06591ba8c6f19ac88f46238cf2443a306c4af00ed017e272805e8c032a340c845db8cda3f922ebc0c91f5916f606290ea8aef2b5479644fb830604da25dc3c9079e0b4a19cc52d09750cae1f1871905f6159c07b8ca90a210c9e9818ad30c2a01da0a2c0f301ee16440a24297830603ca077ca530ace20e409a80548083010486180cb018a423c7e4860106561c5486c404188c203bc50c88b324be490402090d907de144c28d8fc90c6e039c0a08047040a06d4327850d219a188c33490ad0ac6436a020c713008218347e4404181de1184061908f101242b42b28041093503be2cc80ef21b21c4c14b40ef8b3200ec23083271f9218dc077810f0b4e031c86e908f07b20ce45ff80ed14c50c9e061908f0e4201542b385d721b503be23085bd07de2274474889b10ca166421b83e50076123c31b80ef03d608140da864f052f1444866866b0aca42b2077d01b09f60c8c2bb808f0f2218b48478295052e0c9c3998bd10bb603bc6498ab68b7b166428985bc8c6f3f241f184610582423c063901b261e3d7c31b85990b7a144c1f7889b116e10ec24b849f262242b22dec3b70a16436c2b285bc8c6f118450c92471166144c92083b707d6436c206867518d242b2306c32b21861184297804d0a1a16642b28a19215a22cc920862321990cae065908f0c02436416282a706562902300c0c92036032c847846103e6168486e85fd86a217622ebc51b248e16645d485bd8cea42b22d1cfc90186423a2bbd0dd0b320c8c19687970f32423c52b808f114232122a8c34d0555153608180f28a6317f41c3816a8a571c5c34987b28a0b18641fc84e509291406389852b0975137e1e3831714c5136e2c2857089af032c81544bb89761432128c2ab054e19fc1ba80748347193c0d18ba8800f001c12844d5800e28b225dc0071419127600388988933001c3ac4243800e090a24ac0070e0912460038ac28913001c3424485800e1212220c0070881115e00386ba8897001c50e4431800e1a02216c00709310afe00382be8837001c5304403800e2aba1eac00713790f46003899a8797001c24442d9800e0b621e1c00708ad0836003820c872f001c3a34393800e20f21b7c00710b50db600384d686d3001c2984173800e05ca0ccc00703310d9e00385bc86cb001c4574363800e230a1aec00711f906fe00381be8657001c1b74329800e0db216dc00707250ad6003860c855b001c30042a1800e0da2137c00706cd08ee00383628417001c194400b800e002a0f8c00703e1072e00381ca82fb001c0be4131800e04c2041c007010501de003807680eb001c03a41f38a2a491a0d1c565000e4c0c30a8ad30a1a18f4248411185f607143b9831f0e7e04420d0c47526dd067e02b8aee833b08941468a7c82eb060c40d815181e60516189810c8233109463441158ac216fc28840a78d1a4b0204fc7192549026e40c88bc80db11d434786c680a3168421e40438cb626fa020c513248d00fe32d8d5c807b087453f40098e3e0d3c1554007800e153401e8007001209bc43680070012) (q (ReplayFast.packedGroup 6 0xb8415d82a2915f158c452c51110a714349818ad30c2a17ac466807682ff194c3bb40a5814a214c0bf414d8b2a16443208639029a1232218c3750861228e30a84e500ed0ad613f83cf07821a6c15a42ad874206d40d9831105592266332833284bb0ef41e4825c908b119c10486ae8a4b18642d544e38a4a138a095c7150cc21d4c1ee8a4101ce0dec09546a588ce1a92420c27f04ba0efc0f0481f85d60d0415147e7915a06cc0da828500e91cce0198691043a00f410081ff036a1eec13f873e8d03101c98184230d011ba618e81e082431eec12187e6801f199c33586690cda1ae402080c30196003c85491bb1fee46dc5328aed05f6047c7c38121088608bc8828333255e21cc76a8075234a0b340da83d506c63c7c8da8271812e119413a409ba55e100c166815701c1003e33386690cda1ae4065800f030e15ac07b9303097a026a007c3df0cce19a433686b90082030c065800f0ade401c86491f90dca299497991191e6603e47cd92dd006a476419992af15ee3b7c03a8097059a055c0da80e106c603b48fb81c708ca08bc13a40f987be4c3a007c00f1036202c04dd0c505f647e2007cad32606003c43984ca801f4c0c24b8409081a0f7c4e58271216e3f147ad800f213a205c9798ef6801f10345698485152e108c24883fd1dee3afc399845b012e03e421d809b001d09c64e59303092e10242068ad307be09c48ec90071f364bcc79986e9102e464421184910e65205e2308a468e672b4c4ff80768dd34c0c24b8409081a2b4c07c8107020601dc4268edf0a72025c1fe800f08b6309440b427187be0bec08f86e30dd209c411b87748d73032c063866d0cd219ac333901720c2412482e856f15da215427e45b587e205a22d5c3f925c613942484329880e102427283288a9f24840da451f8b6a01dc27986ea8a0710242a680f3020e10d227ec2fb023e329407b44af8d961b3c3e9887682234ba405dcbd317290286181884c8083032c06386630082028405d81a30082031c82586790cea4064088906a86bb19d47dd41a990fa0bd41d580f0834f069c2088e6a834f2cc482540a1814241620a7c675203d02ee02086630196031c05040b58046007427a842a8143193c33686690cd60284824901712124182050c1a3202604448274041818602d405d80a10082068c44c4041814202d405d864f0b56040c25785670a06143c28980410fde19a428f40418a9e1a8435c84670ca216ac97983e5016a02ec24784af02061584327850318c60d740018033014201040d1866307de226c44e88e111d2053c8d691030e6608240d381a909fa1ab2281c6510a06231a257c64f095e144235cc65125e6028405a81a30176053c78e45ab8b5602d435c80a1017623cc0d180bb0f3719a48d346b98142010405a81a30176153c331864f0c5a143428985ab235a3b4c8d886b90f6e1ccc474889d02ee469a35cc65f235116ae05a80a1029d147e32f91e6895f1944001836b82661532050c54f016a028425786b910d2147c33a866b0ca20bfc00185ab005a00cc7d1836b093e08240f583db065a144c646920c895f19e433a866b0ca2193c32689ed219a044490040a1816a068c2a782ff014212bc3368f20895f19b423081a30cee47143278567095e0eda050c0b503461944327864d014227b485691bf0222230a396cffd0cd23fe2050c2ff016a068c2a7851f01423c9c2a780b50d7223ac434851f03461944327864d000600cc1b5820903d6244c191832d0f6a23f42e487b08143153c05a86b910d2068c17f86510cd219bc790800300660dac10481eb01420cb48e346b98c9e4d2446e46039aea42ca2eec66d2389147e32785670a3e0eda020c0b5008217740d182ff1e4219b43348ef502223c9a2eec041016a0bfc2d5c66b0cea19e479c832b1df1147e22f84af8a2614441e6c599248d010602080b5034602ec1e691a70cda19a48538111235d0f3602080b5029f02ec33586750cf2478c19590b880830a5405a854f0cc61944327864d0186032c06388f5029e0dac10489ed008219ac33a8679079a4802020c1a3237e19b433480410222472a1e6c32b00810dae1b5866b0cea19e488f832b20f50dae0d191070cda19a483b8111221d053e23084af08c2068c328864f0a3e144c1f792471136166440f88b711c21444023843b0ace0dac2ee8603261e053c42088d30b561944327864d13da15f424f9109079a443228fc4610ca2193c326850f191a1664923843d116622e492f924111ce22a402383eb06d6178c2bc814f108a233c28f872d0d5e1e6c4f69124895f193c2bf81eb0b3221a42879349194108fe019820103fe0d1c19d823e8883104c52340b59146153c06580b523a611048d986510c9e19344f691eb08be4c3c7c9849f087619d433c88b323e2430492082fb0d4a07140eb8edc8883032c05a84af0a9e118422044af91f23cb2220c0cb016a153c328864f0c9a27b48f5800300662f6c53891170ade08248f881eb12220cb48f940b58cbe1104335854f019602d422f8461236a23e479740b58a9e198c220866b1206030c06584af016a1ae417f8f1e8d7323e44528bda895f46d44578bda816b193405a83eb1136219445b88e111de10f4334866d092e12bc5ca91f921922bdc372870d22321f8c37744afa37642a462283af006646f435c9104816b) (ReplayFast.packedGroup 6 0x21c2228038849f00e40014241812e1002005c241049e002c39f89c685031aec4ce420f841e3bf433a8ef4841f19e433b8f26828f051c140865b0fe6083c02089a50cb6193c33689091de1051e3f98041028e19a478a41478fe6051c35dc6690cda3bf21d8c5bb0b5e1aec24d42818fe60a041d8420f93f6083c3358a0713f6010478389511e4d281e4fd8669041f01041074a0581be1efa4fdc7f30cda19ac77a49ef820649cc0eb8078876319b477d4281828e010478740798046007403c8281076104ae162812a93bb2c3c09e49c581963cb24cecef90cee3ce23f9c7f300821c94786899d1e42051c77c86771e72269617984f6933b01047868679028e3be230fc6510c9e0b0407282a914f603822aac0350b9604fa107c1471e1907c6107931b0aaa187c38081f0828f0bbc0a342018c9e193401986ff0401265e49482a686ab0e8c41e83548f87162c3e14987862e1cfa4b6c21f005212da049c02d0125257601389dc92b3105c008486f841221ba4aac64f0c9a331a4a8c2f1028f2aac327814704a1252e29e80e492931f4436449478846154c20444b9897201da407c423101d217618e885c90e3456c333915689ef15bc4e28870870f0e1c27b4935849201d228cc9350a323d5249ac9fb046608e485047538b5e01da3a6c74d0ea6163c72846018ade2e542a681030c3a18022a3c54705e224a63b982aa9207289407b459d8c32167213ec27d05021cf246ec2fb01ed228e15482ad1581050e0a187ae86030f04481400d860200321d2c7250749122633284888d9b1b3458d4525884a1492095c53d025510b6332842c90b7199442d45e58bca222a03fc61d00fd1cce32f873280db197403648a18d2628a2446c33514691306260840690930dec424488b8bda228a1cac69707290f4651983d090b707e4243822b01fa09cc1c892c50d99006627a801913611e4644681c28d9b29f4332936f032e228436686cf0d160e42315c62b0c9e24a23abc261050208c4132474b8cf2441a2efc6190de509d623382748b9f13a437945598c3201dc2ac84c48a3314647c2459b86fe24d22cbc01501e114862c580f08a3308d47b444d9a06e0fe6064915a82d7040c0b543a59392146428d912e86fb19b4904435f81963d6a190c59101e90a6e0658edc851f19ac903426b846608e486741b988fa0fe20cdc5c300ed06067b980cb1f25034646e8edc8027276c388865b0f9a1d2c34683df07ba03440098180832b18e4320848c83031a343d540d18b3613b450b40138e221f344ce865b0e960c6c00980d1074a0d8a068c7110f9a267432d874b0636004c14d837d0d1a1a84392879112aa08ac0d285cf02ce1b1c2ef828900ea10c439f838b01e20d7c190888b00421d5c369828f00ca06540688597030226944bf8521130d06063088181033506564cb896d12b2259c4af8611037209ac42d40d181a2251c4a48951129615e426c81948b9f08ac1f183dd07c2267c2f685cf0c6612324aac2d11339165e4ac895d12aa254c290c57907ce148214dc7cd0d1a196c388874b133a0c6c00987ab06960d8a09ac1cb0f55004e02189db07c20f8c009868d0f9a1c443d5899f0bda185c09a85ce80271c4432d87cd0e96010c34686c909de276c4f78001133a13bc34687cd0e2203dc07985970f56267c1ba8431053617b438180770b86004a4f7c589133e1f0e2f6861300ed17860008093011a0a0439f459b8b2610aa290c5e10a42166c3e149db8d1a276a009c70b0782004c1aa45bf8b7e01da447c2f30ace223a0f7c9ef05e207ba447c7210eed0806019834d0562223c100417f87be0bcc38d817f0cb114a62d985290a150b9617b82e500e9280e38c8510923b0ff41fc84e70921077603a836503ba06b2137c65f123a09bc5bd4a0188c207ca4ffc34900e927e616880e693d323bc23280971166497c6a349e7869a0a8a4f2c19f152a13d41fc49e3988a06d23a3c2ef15561d1c03a49d982aa4b5a11dc4b3095612442d5823b07f91e961f187191ab912be32d84ae8a03198428043af875e0c322f4d25f2482011c1f78141151d179631886390f49178e2298455006a17422efc5df0bca17842f18a888bcb177c54185e918d9177e2ef85e50bce2a4203fc3df07c201fc26349d78196462a4eac00114010b5e17c82d6939f1804079478d875201d2190c59706421e324e4cfe31fd614547ee49c5846e03d2424c7a31091270639082ef03de0a9a236c46d00ed2676388865b13390f662ec82c1055a0f62107c3e3056e035c6ae820f05ad267e388868d133d26fe229844b260522be38c88ae83df1dcc0f7475189561eba251c2d10f96320c55f8750841f1944327864d041e128a3b9c3750cfe2aac3b949bd82aa0382293c55f0a4e01da4dcc66505820ab41534773924601d23a0c64f0ee61d0415349b38e3a0ce24d7c10301e126b616080069347183c971462ba55e0bbc160862a841700ac105460d897a1832292ca970a4a101a4d0c5f300ed129e162811c85071a4c98d86f30506129a4cdc2c125b1258e160811c929f193c49bc1c50366070c24e81b092630b042a3492f84aa21f2494c2c1266d24461d083a9026d240e39f83ab026d23760658ec891a7095c207453180c61b3c97f8530919f00945fd47ed8e3a0f8c3f648c38572002a444c641111122de30b8ca48577))) (q (ReplayFast.packedGroup 6 0x2a2606591429507032c8734a7f8cda40ca53dc66d0ce6419a536c49700e529ae1df819085db1c7c1764a6187c248c252ec67522d1296e88c8669222d1d5e3ab81fe94af19dc339866d240d177633b85dc94ab19b48ab4a53818e450a528c6772375293e063913c94930b8415346618a7a004a29ad0370cce40ca27bc487099d0ebe06584f681cb0f745fc83ae809f1984182853d147603941fe84ed086618e4083853502d205840274a25944a413a25cc3df05f612e2421c8430cd619c483341938ace064a522c0410cb116c62d88c6287b7125c1ed4a258cea19a482548cb83d622c65bf847a8ecb0adc1864741890e4dba35cc17f0fa516ee29683b688af168423d42f388ae0bcc46585bb0fa60b9a2ddc8cb02fe0b9a2b1c5150739115e46582e708ae22bc45844f78d72416222bca250ac616ea179c66d12a105fe2b782f30e8205fa173c6790cda412a15bc56f25d213dc15b82e70ec907c638b81f08013115c00447fb8ff6407a3e2c0c31f6d14162df83dd0aca1f149884425952e1094282840694730f7432e92b8922b25bc48a4a35819640f24d2c3030869049e2b281269197232c4d24a258cda4162458d0590d7240c222bc71f08ae00044584457869e115c15449a5a03e19b48354951819640ca494c71d1149232e33b87fb8cd2406227ec0f10ff603d2235c85b0d1611aa25cc1c7172a15bc25c8003010e187427e48838e36232a194c329032d1f9e16887cb0a7a220a3a6c9a50e9a1cac3f382f10e361f9c4948ac0857f0f7c15f89512519151e38d8546934b415c334905490a70b44182801b1295212638d89b91335039633083dd0206000c29e83fd10d603941bf804e903f109420481430ad212523f3c85320291f4e2b789a502fd1e8e33285248cb70b0440f87e686f30f7433082c50cb614f4073837907fa013c00146018c024b723a6ca25146a414c51c81938e320bec3bb417b85de4cca047c7210cc60b0c0c9808f0e9a0e8442487a30fa605ec1ad4a418c2e1532512d057144a19d48234a39a0a6289482385670cea415a51ad015144a19e48234a25a0a641543348a24945f2c8c03a48538cda4152093c71310a6049a515c721114b15944524a25915e415a50ec2ef032518062b78b950c0202142a64a03858e1e0a4d0c0770c1a109c203458f856e163c18a416d89ca2682027c5fb009e05b20ecc0b103b200724e5c0cb1f0d26fe859867121bd268e1ba83568b4b413c8e885a5237522ae06590c88f2f422c064900e82670ea409987968edf087436643158ede0c543bb47e98aca054236dc10d062649da31ec65d258a1b321fdc68f07f5189e3538072897315bc07b44ad895a12e2229c4530a5a05f41fb43858d1e0e12307c197123e22642c684328b7f1594229c52d0c1e0ff21fac3f508a516ee39088a48a9718bc31885428a4716bc31045118ca61bba0a2c1450c3a4c421fac523084618f41fa44538a221d4422985bb0966152a288c4050ca6143420484210c4e14420a8c15101ed0fc636d84ed07e2108c2df850a8fb314b44d147c58aa614b42f6861525f11b6e2f685f30a1516a627885a88c4f148c2dd455fa37a0cc482445538a5a142a293c5110a161c4c31344ab89da10aa202c6db0abe154c23684ab080a149c2dd87d88db71ebc2af855308da149c2dd87c488a71d442dd84528c6b0a1451545d1a3ca47743db91e08b8311fc0cb41bf87fa06fc971446d88e611b22a5c62100ed147e389803e896b087458d4479876e159c28983cd1405115638c833886db1a5425a836d080e1b6c279882e86db12d4981855b0ad6101c36d84f300ee0db401a82890d2a11e422989bf0be2068421a886b0fd212d4981855b0ad6101c36d84f300ee1a5423c84530be226fc0d0843510d616641b680350512152c20688ab018a289426a80c91f710a2625a8289080e272c2c3869508a613b42b58a2f105d0e6e33b9118851311542e083e50a3e12d41b68035080e272c30985870ba218ec2f885eb0512197c21a8333073621ac31a8c110182401a31ad0170cee418216ec0c11fc50a2628f836d006a17044e586130ba218ec25a803700561a5436d82dd0c6a06c437e82888ea7119c50e46e18cda3cb236dc4b50d2a1baa22ac4550b8312d498845bb8b761d4a22ac51f096a1a542e0845508a600d420389cb0b0e184c2f1863b0be217ac36d81a1086a40fc43580c11fdd1b6e25a86950b82114c28f84551396184c2f185eb0be218ec2cc803500561b8436d918d23263c6487c903f04120cc40f588671152030423d8fef231e039c1628c608db712d436d45c1946a12d434a85c1080d28d625a84792606156c1294a2f88f211bc03b47958f2a28bc198832d205528be96790248baf175c7eb47e9819203147d843eb8fd20faa516c6692315147e25a84071396161c34a851f08a628b423c8252945b12d420386950a3e114c2e0c4ed105d147e25a84071396161c34a85c10a3d28a60628a25819603247d74a1da4fa12a250bc04122ad284e3369116942343947b5823321092836336918a89af032426b4253880e4c0c2b58252940f281c504d12f019240aa503c0cb1b6927ee064903a938f032c87c499d818e409a484c0c720c520ee24b883a85134bd411682890ddd1fce0e981d500e91cfe0e981d50cc60f5435dc2cf00e9196e1628a408803) (q (ReplayFast.packedGroup 6 0x45a20bac17501960a5e65d91f882eb19bc3338119819647c202aca2b0aca01544e18175023214143a6417589a6159402a82972606102456984bf0b2a05d403b450580aa22bc08c856510161b6a269c11900aa0f7c98784d30e9a015428281190aca202c2698a4b018e2afa269c5651386015208cc0550aca22bc08c880b14ad046602a8565101622bc08c83f507ca10dc269850587be000c2b2840926060154042808701e6006c0e14119823210dc02a83df0a52346400185050aca01549818947010a1fa2294c119086e134a0bac52902e90fd61fa8a2e89a7159402a93030812213425f8639119a165414b84d28837030c7e04119823222bc20d85c92335106e08c856500aa202c457841b0cce46822e4c56500aa0464405841a8b5f3bcc4cc450b8b4e126e1988a9c883719bc334919682bf057c09e43f58cde182c86743b18e3a18b42e48c8d0d1a1b0c3e787a883471a3c14c408f8cce3b22041d27303ae01e4001405581060ec4390805511a222bc2b281a308362ea4079849b135a023c2d787988763020c1fa88af0762142c041836d1236106e2e380352456106a1d8c8af0a16020c1b680c707622b0c84a43b18a16031c041836d0cee249a18bc5bf05e5049e2e4899e8107020c45783b1024d04ce139831701f9049e0938751026622bc85e4133824e1d441ef83ff11e604ca535c66723c529a6063874c8f5f0b7c3d74751824e24a4285c3df0aca04ce0d1840915a60ccc21a83030b1a165428580f30266000a202c66f14d10ec60938af480ab1d4420283b100a90fd61fa840525a24c0a534c66923bd292e063908891a31c845d788d0806f00dc96e4a2fa1a6199c86f4a0f8cda4672502c669229924a633490b8921b1c6432c48c5a2e619a48b246db818e454433791548b8310842e040838db6020a452c6770cda4832451c7130a5e128a36dc56510a21b6a400c497081a205a3cccaa30a911d8e0d98abb0369149e332919a810704642b28ad318d24c4436d89470106231430e85050ec603ca189c0e705e706cc53481b4824f24a4093414587be4a92093ca2b024e22bc2938145036e10dc17983df0aca068c4528ad318d24c443298801099623143cc861d24ee03cc18982fd077a0f043eb88950d8e1b249a08a0e85e70bcc563814485e7051421b856510a21b6c988849718d210341ef81b70cee19b48cd88171e72031c97982f286fb19dc1be4527915e228c0a281b7086e0f7c2b28ad32622200426587990c62187493b80f306260bf41d0816f02762c9c3f481190a4d228e4578145086e1594634931110a2103424b88a30db74c4463485650232251c04189cf0a0a1b6c535810c914719dc33692011496466a04ac34d00660d9c04a888d12191ebe57b8a2e828b28ac0a2460b8cce19a486f41458f5e10dc4518565034631a49888145140a182c0798595164e0ccc3f44b278aca1414281460b8c1618745328190940b4c4424b8c69081a22bc21b808311f219a489b88171e2905163d79311092e31a420688a30346159421b8145066644c442686310b2a273c40b88f91e19228e3d78c690aca010421b8333028a21342ca8303119a03cc3cc813325b91ebe45787af1107220c84647af886e1ebc06180c70082159463493110262020c2a98faa8f5f228c06387ae930f308485247afa622125c634840d0cd2407c85287af148d228e063901911f23be42b284372606102424b840d0106205c84f48838cd24252035c8ef08ca12a40358d4690a719a4767414583460ccc9888c690aca251c3828083026207542828799021a05144e7450d8e32163c2864317862e248416947f18f6e119435547af88c2497414042f185e2220a281cad30a050e961f283a48b1f1c5c2c741458aca0512310c0270fe109f61e4827c8bef1c6c4514301877e0c0226fc31d09bd106e20d931082df17dc0b745dd8cf21772291c85319050fee23a83fa8a3f0f8c28f447388e6148a2cec4e70b3916fe1bf8a048b6709fc4c3407f89d601fa04ec31f0139128e33184a287e300cc51d40838aca04644a383f10b7e1fa430e80830b661882258c4b10f5d0ebe06383ae83e307c43d249db87c6276a590c66922bd2c760608fe496330f7c6ae4b118fea20ca586c66d22612c26336867723352c1e33690fa95ff19b48c44af58cee19b48f14a518cf229424e4c0cb01863fda1d2c9c9074a145c8ae4af396e6456a578c1b70cf226d2577c0c51d692bae020830c95d3030c75b4ae78be61502572cae51ffe030c8a54ae5818a032c7f04ae38bd22182570c5ed09152b7e1868a9095b32b647964adb80664b7256cc8f923652b5e0e58ad1830a2572567c66d1e552b360658f18959719cc33c917e959303147f24ac78cda19dc8b4482d88c229c23edc6930e2e20b43ed4ac5a48a10ea4efc03306a610644ef81e6958719dc3399172958346cc8c584251db92afe339915090db19dc8d745cf8d26173c4364ab78cda3fe2558c0c11fbd16c638e85b0955f13a426347db8e2e1a4c29585ef8f5617bc3ed48d58cda44fa3e9c66d229905fe547866d0fa605fc46a4aa98cda47aa40fc71714711496292881e954f090c0fe4aa58cee3cca550c67723b11f4e3e988d4953319b48014a978cda474a54ac67722bd2a4e0618fd685130a24548c66d0ce647b2547c66d23652a36816836d206d) (ReplayFast.packedGroup 6 0x23e476482711e1906ee1198665036e212416084d5036a217c10281c903d2218c4338859115206ec16a82a3064622941be84570d85057e1e3815e8b5f0f942d742f185be0bc20a1c055028518de31b841e86f319041bc4831957e20c24a5c02d14e90fd652b83f48b270b444a5452580aa1492040c437010102762c9809c8eaf00a43ab4b478a2a4922458c8b125012d169458912968312a49458844967f08cc3b04b3d8e3a28e259dc7010dce224259bc66b24192cd60628ff296670c0c2194b319f3619a47c94915a30619a48bd45f58c2e17322dac71d0bea143a081c3dd020616d448a4b2d8cea2cae335919a964f19d43358f38963b2c748194b21a45244ba477c49f11dd0b7616e9030961b032c3de4aeba1d614548784ac99592455a05cc0b9087d2b0e33a866b23e125562f488b28beb288c2fa895480f70f8403d43398c9a194c19c4abf8ce219ac7cf4abb840e020a298c66f1f1511d608f82fb09f9107e8878669220d0e1600c853083431654219406d87be1a3c32e8475034201b420f838495632ac48164aa986da1572050c2fb1ef5006e00d80a090df119c4374aa3a2da199c8b14a958cd23f92340c4830a724dba306c60d0d012a2633391aa90df08e44374a7f917e16444de4a6b88ea213a52ec6e509a520de06591788c4b032c78f41d9820618940ec4037806e020a31bc6750c6d0a3e147883694b3442c33391069497031c827458d949616323cdca590f3646ba52cc6750cd6478a2c6c58d228d292e33a866f2285057e2dc81cb02bd101620291e90cde29aa4a8c0c912a1291e8dd8669236528d68a38669227d28b63358a5c9387270c8a14837906e333c8e64a278cd619c488d4a058cd619c48ef428f8ce20a3a4e1c667227d2686335867122c9163633891728a3b032451a41db85ea03da085c413102d02d612c81830a3900be32a802e8047217449181db0046042c2c680b48a3b00b4049808b0a3a070a41bc671106d249606590f4918b17b42e648b7818a3ff2457c0c3018e3ed2147c675051d222e06580c3200921ee54491b690d748dc52c48378cde199c8e248298c7619042a148278cbe0d8c36540ff827e03fc09c4823a00620760658fe48f231e441468894900723340b6480185f620022adc85d0ab60b8c07a480191ba03d442e84028fd318c430c861d02a11f4e31c86310b990ec609383b08ea3159c08f80d3116e23721bcc4f111161be2095c53d06f20b1445f812a8dc7060c513881a8c0303243a6459f85f61b8a050d2e90ade0bec050453593863f1a28bd2e910022e52213c8af218902ee02a83f1075d02e641380728107020c43d80810fa5020e43d8081211221ec040808300364552041c87b140a0206462808110f60f7c0018083161a109c979802d01ae19b42308677018a45a47f280bb017110a633690ec884f020443d860114fd035e3368f0c8107015452a4081918a1fa443d860107be000c29a859f103a4bcc0168081211a3bc4419808307be4bcc778820908c229c433481eb212a0c8c41188551342249484b85a1073a145c289815910d5020e23083df211e197c334909501ae0c3440181f281030f7c43d833324e60204041865f045e10342138429105220dc3a992510b4245c43a885c8906f03140818ee89053249c2308753148e3dd4250916c903b40cc8078669003640ea2cfc3df2056421489892f3066649cc0408f050c9a197c11784272266199c40e9221041244d42cf84970dd514d61ef80030fd221ec3008a2d106e0ccc93985350cc6197c1268829204643b487892f30a2a020477f8aad084e10a42d0866921ea1d448794837a01e00cc839453587be000c29a8033106d28b6815803321c928ae78a86691e19249e78889078cce3c323f4c87b0c0201541ef9031211644bc19992730cbe311411792f322b200cc78580810fd243aa43dc8c5019621ec02a8a97120d02e60818eb90172101a483c87b0c021d341ef92f3120e032c49340b989d602e2493c055230e42dc7948333010249cc32f840d045e1d4c8ea49078196015456d911090f721ec020842490f7032c43d431385a20c4a314c3df0c5121ee5158055145a249c30083df000628c452586e108c219b482c91f3005a0cb47c982330cee21ec48391f094970f7c02a8003149619b482c802d1f2608cc230805507be19dc53891f1095218a48f54a4b87be015433b8f330ce62bac7984a3180aa28be1ef92f3075d28ae0658a2f15b628ac02a9116945f01541d74a2d924e19b40658055231528ae3368927924e032c02a90c100aa003a4e1c6691f9d26b60618fc49333032c80b49478cce19a479e492780820cca492c5b90a550206040840680374ba42d682fb00361b8a040d27303ae0202479c07511a3092443e48c58cca1092457ca91124921be37b886e8fd310343a945179de23efc28b8aac8eab1d548508667213d1ea655490c28f334204334907a8eab19cc33691968ea30f7c38b830d14621d542ce83148db7197c13981b5043a00e2300c0c70db6032430040d7a126035c847460180aa422c3a8810f00aa03043008fe28ea3015454a46db818e032408784b900aa1592361cc1123e219b4864460b818e422a2e4d1630cd245ba2b2cb2122ad07660d481d900e90a5e14b866f0cce47c2294d1370cd244c2282ca2d2321134e462866f0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x31c3a680f91f2208cc33b9281012e47644318b9524fe29b2138c0cb1e02444488286770a2e446205cc0bb0cf209dc8958f05225a020c05c80f9141102e605d8ec1050644e489785a107be43940db8f6b1422025c3398271017244d4899849701522e5439142778cf209dc05d80cb22f203e46da42778cf202ec13b8acd050602ec0db80cb2326301c7c091790ec219dc041886323223b4493f883b172910be233842e8a1b105c4ac86a9100d10be1048ae30fd50f6e2308478850b0a1411683c703c10a0e14183db0b8a01342e2871d00aa0f8c43c8add160616d42ee43db87b60a0c26a8055085e17721edc679050601541ed88d4885f159c28643db80820a0c38e805507c602ec33c86730fda2b74578917f2392117c33980550cee19e423c91cc856f14bc4fc4283856e0a0c0db89630d850ade141885914a90a0e14182b7069e176215bc859036e19b433c82b710660db489f42b78cda0a0c34d885901760adc327865f0cc644c48b1914d22ce2d1c0648599085e40ca15bc6790cda21642c9913e850721642938a7b056e1c7c16083d9054e242c14189ab0c3e202c48b42838582242c0db828306da20d2141c3df0e3e2b74160890b07b20a9c48b866d036e03243fb90650e9a0a0c28a83da8c1b19b430642b78b26198c15b8ac68b270f7c2c9480b81da202a54fc0831d8929ee42c866d0cf244fc160890b153d29d603a81cb031306244ae452790b202ec336867722620f644b1852694af02ec52b4a67a25a0db489a4a578cda19e48bd4a51858217da501c0c720c1216642c80cb140606dc3614a0380820f7c56f499d91f226724e3c0c7136723e43a649a9818e21cc82e47d988be11840a347c3830a03da3b7c365036117be26f81e086931c5c34d83490bdd035606a87170d791d2638b85cf0de622242638619062917be2f787b28b77032c8c8425b84b60634045445381b203c213bc9c7017702ec13b8665136509de22980bb04ee19941ee8593836e2b1c18688328a4714cc533445388a606dc1be44b58cca121c11580fd0f764b140ce81e088ef170424286310ad20c52229c3dd0176199418680cb152108d611a89a88447088c56b836487ef037c00c8062867325448ab42778e3e0f4a137c473067211dc2298748824314b402a81a10fb24b8c1fb864f0f864a5205dc0bb00aa17742dd80ba8207010489f40bb836e06ec13b83dd266a02ec13b81b7020604843d441038cca00f434086910e6612d4137821d0ede11f426f845d033a040c0f041218176148c0db82770cca0e5c090859301760fc4311412184ee1a5c33288ad0176280c09082430c460b0442f8d7b0dd926e637686f309de131a48bc0c914f5215606482e6906b032441a480f81964532374c49f1ee51ade407885519c601da13bc6b70d4209dc37449098cda19e48d3486d8cf221b2425c65d0fcf1a0415d46b781761ada3a5c66d0e951e8e065916a8dd3219c42485dc83cb031c82e409d88d61a0429e87cb060a320c4f982d10fce079404e46b784ee1ba413b86b70cf2032c8a046e98cf246d235bc2771092169633b86792395148e336867323f90f4e160852284ef19940db83dd14761e8c2d2868108d60aec13b930f07a60b0458880c710691836064902884ef06dc13b8af487a719941e942bb99c618344668a6684ef1994160885f0ec60c7417082bb01e209dc07a45a5836e1ba42d246238196032481a45a5836e1ea433681458196458a05dc3dd0176051458081b70a8a05122c9c66506ce0b041e9c3d310bd15161cf836d0a89148e4dc82a889370cb43f541bb8a46164a0a2c1450b4a06ea1e9c4df0ec506ee1e98145093606ec2d2c3dd2669126e332814506ce0b0442f88db09be196a107c66d0cf246ca0a2c14510960f74107849b0d6e4c3c9188679234a4124882850b1e3d126e7ce9161261e2422107c14510962124528414590960f740a28679242e4c3c5f54145828a212c0db83dd1092245c98792310cee19e4311820f0b4a413c24d91ae922f212433b86791f1d05161ee89171692051248bc84b109229d2425c1b710960f4c36187f51521212e0db86a10dd20f7452b930f24622d3c3368b11122e2d4455f87f51095245e33b866d122e1fd488f4b518b420cb40638a9d1dd92c460db8b11158d2d3e1ee8b49a61e147252bc1b70d421ba40ddc66d1b7105160658f7c817702ec2ee80bb037619940db866d0cee295c212911f028a164c391866506ce0b0442f88db09be10943b146e98cca10945a445938f96320c2c982850dd12d365a690ec9693199416081b510be1d8c1428311063a0efc1e3822d054626f41ad40bb81762d225a6c0cb222d1e3e3368679238d0846108878e969321244334a839506441257aca91019620ca560c66d224102ee5608af5109202ec52a4af58196212433680c907e240ca56cc66d23e52b060dd8a13109210a606584288c4719dc311412184861a5c019812104060a26109834700e906ee0dd8289157f2bd452b836d0bb929d633b867923a10a260dd88490512219e22b88598cda19e4292c0cb2365115e3368679227d0a2622b866d01960a248e94457836e19b4419836d22990b560648a8c837719e40db81bb05aa2b1c1bec0cb0d850b560dd82330cca0f9416a866d22ae2b041d7827115b10b561198665019619b44a8913f0a4a) (ReplayFast.packedGroup 6 0xf2146c07300664b7452b40d780e60a0c0db823507be0fcc1b880030066035c01ec21d0d22274401e86db08ba0a342f740d78cee0a0c0db80cb0622035c4fd43118c02147431185630dbd0c0624f84a122fd0a9e16081dd06ce0a4c32782a9054e0cd453180ed01d2140a149c2c103ba0a4a121c029043607444ec8621051616a40d8864d03fd07de019824303ed0b565ca92e905f2139c4d241fb842606c413f81fa83bb236c10d80290df6193432781ad046207fc153831103ba238a149c3670cb60a2616384df036509de0198219067612da11ac6790cda37b2101c70b088e18ec54587fc83fb18c4309831483ef080c14481fe82c70414531414584861a5c1ac8075042607f2039c14500e610dc4b18abe828b051403986790ce6058c89e836d22b5058e33c86730cda46cc1b689a88297166445841458ce619e403980cb10e60b5206bc2d119061f2c331814481730f241e382cd044e1f1a039c07309aa035c336915701760a0c03980d70cda462c0a587cb017208ac33180f9040a06dc3d491d323e6117c19680c70afe0fb482c414b9426035e03987cb017208ac33180f9040a0b4414180bb0cda19dc33c814b019645348b5913122c6117c4dd852f0646035c819414b8f9608ac1688c830cc60a0c0db9107223e020c0a2c70f0ec6128c18f814a81af22fc119895d0a7617d205cc07319061f2c33180b90cf219b40db86c3152246cc387808316320a1205cc0b900e61f2c10282d10cc602ec0a2866d04ee16840b180d715a9058e33c866d036e2c243aa91311e3645ec387832d153a2c648ca4145817201cc3e5820505a202ec11a85a10196439477f80d7943211844aa40b9952e19b44074073850602ec0db80730172193c06b82c1054e0aa41d082ff06b60f241e3822702c20a7c0d682930b22078429f80150be6018a06bc0b901ae19b450b40d7850602e432f816301ae19b43d181450082459a0a2c5a1168e051206bc16301ae0a0c05c8073017619b433c878b0fbe4674898917b0b420cb44d588b10fb9058e039866d121228bc8a640d780e6284c3a588f90c1902e603982830172035c0b182c114a206d4139820503ee2a8433b867923f647dc8dd845f0a5e23e483041f785060b0413981b5040a29440fb83010cee19e490891cf241e26ac22f8fa900a2493c5bc4301858209cc52886770a4e16845a385a5019223e483741f794a210a4436416380e611a40b1915d0cf246e406388f920bd058e2348a550172035c2608469073601cc07c82830ce6142c115827301fa1eec2c98155004e08cc0e889d902c6166422d85e50516173421e80750c26185c45e830112ba20140fb83a1167e206c7cb459388d219b4655450b8cf20cb407c8283018e142c11985990a2e23e48da451788be11ec45d843c8a17412482d89ab08be3d3c5388b3e898311a4039914b0cf2271c8d24469873601cc05c84690982032c336916689831684260822b0cda25440e8845b03e5130606585a1168e19e48a088f90c4511a633c8073019644ec214c0c913650e6e039828304ee45841418679237a031c47c906284ef19b414187a281af02e42148a5104ee0e6c03982c104e6035c2d0867722462d1c893427784ee10a621490eb00e619e44ce910487db1664119423585062492119c155004e285447f40f9859a089c0da40b980e602ec33680b904e60b0411940b981f219e433b8235017201cc05d83ed058229440da9191233e468c8c182050b42232c19888f920850fb633680bb0467462c065913081f319b405d8283233902e605d8b0680e70a0c05d807301720fb423487d901f2051c37082330b422d1c3368f36846719b479d40f98cbe0a0c0db84c115b219b433c87a923de46cc3db850b1682416411980f91f25130628b85a100a249440f9866d0cf219cc45e840d23fe470c9028805098208245bc8fa08a2f0a0c336878f2416480c28a80c9041248bc836889b01f221945bc8fa488d32b3c54b865f050619b43ff87ef0ba21454233889f10890fb605d828300e602e411a8a0d01760fb43368f1a87db0a0c05d8a0f0cda46643ef84650f6e014444b8912846b02ec57f40b9960e284c05c87d9158216840f9866d13a502e6336911280e701cc52880b9046a0fb428b8aa5058206d41028a5108c211a4293452f8662169c2bf44698bd221842348b790cee19e48308f9b01f246ea1f6c3ed00e629440db828087db145c05c8073058206d4102846107da2944293c2831149145e0398a51157d08d60398a51073608d405c807314a2145c33b8f028a2f0b040da820508c209dc1f6c5a112aa286213bca51050619dc894423580e6294406bc677222902e603980bb14a22c22039c283017208d433c807322ea45148ae91531e261684041846114323b3445992410f02459a039c679050608d405c827700e63c2c89e914b0cee145c8af40738a2a01cc06b8515050611845568ac50b42125c8a48677172a45da039cf09227601cc7b780f90e5501ce54f8233012e19dc8aa8b9525d2125c206807307da49044124277a1ea43a457590eb1dfe09c62d08aac846b032c37080b90cf209c40658277046a2a3c07c83ae846b0a0c23081b70a4e0cb4547808314e2126c3b08b3f03d63e5411a8205036a06c43b58d908a4f46f433b851723f509de14191db234a3ca419680831db6)) (q (ReplayFast.packedGroup 6 0x1dc2b580f687770eec7c680551f32032c3108f788cb70cac3a84621818a18ac7a442a58ce6015432d8621106215f415280411ed919ce02a865b0c421fb47c5866f03263e3a32dc65b0c4201543358673054a15f2339c7ed00823dca32dc0551061188601b861f9eba00dc02a866b1ead137626e8f568c1b075c0d9433d94660cf402243d98cbe0f62226c65f036606d411487f2808b28cc3068045089a24d2124ca3307a20cf412480448c1b093402246018cbe29942fa85a50df9153e32f85f5015208a42a7452f819214ba0b1c3c702c511ae07880f713c20c6423545f595ee299403a82e30be90ae638f833505720d8a2c9c2e30b2517d653287f30389132601684c9050e2c922c5c1cb00ea0bd40c280f1026e03dc2c5810d01b206d219bc2ef066e17c615e82a28bdf13ec36e45a58cbe16922f2c319063a06ca092c02700660c94163810501c2049407844c98992211c59245d18ba2406a06ac1d501a9176e3318b1f0e7e1dba159c24d107e0aca2e9cbe91e3d174606490c2867b0cf44ff45c7818a42a22e2c0cb215116f60658ed48b674b243d745a7864a164a2d2c7f306c62c4a2c9c2f506c515fe32f83328adf03147de4563963e0d8c53e8b1b059e1fca164c65d05122c7c345832919c6108c57b807710a2177c12b8363059201d22a8c0cb21110c2e1858a7d0b662c6a29dca73198a2c6a29bc0c1202514be0608fc48a4f030c845451d806e145e7e080c52139142e49590a88a071e5c063899889f342a427bc66b2181137e40887b92155136e858801321690abe15789be89af14fc39444c182fe198c1b2888105a90fce33583f287b70e9c3b842c9859e2c6a15ac36514de097a158c35311be277a109c213056a06c20bfc1df059100de0bf80cb006e0ac41ed8055153105fe01b817f07b6176a235c31d035d0f6e062866d07b605fc0619156870b199407e822b08d6121c0fc868d07090c4611584f7062112de3289230896b27241ef81038196040a251c0250f09126e06180cb200d0fce065900287db1a341f1871d13d90ac61f6867905610fb61ed805507d90f6e33c866d02fe030c02a913e856300dc158434f81723c82146cab101860a3205cc7b701710d1603a8703104d0c7e32f83db16460cd418f42b985722922176c65f07b62c8c176831e8357199458d885f0ec60f1c93340098e3e1a6c1a2834f00120aa415c81ab154d0d1615e8b0486830b5419ac34505d64b1a18ac0c51fe10ac633683f32365080610082b085c3168450042b1869a1fe2100c2b104260eac03a88c305c2279a0ffc21b0052223418a864d04021bfc0ff81dd04fa0cd218ac029111a086c1c9877d157a194c18a873d051601d41a08b5714ed11a61a68551150e1e3222bc0dd021a05341fe442991ca136c97143ed806e0fb21cec6770cf2446435c910482ff10a41ce817e885305fc01b83f3818a0fb633c8ab687b70ae43c1439d8d7200dc062839b8cee19b480542b789061b320bfc679056e05fa1cbcb1b0c6a217a1b5c66505e60dfc1ac435b943e17321acc7bf0f820ff218fc65f063d045e08b87ea866b0ae403a431f80ea0d8c5374315804e08041a6888d0efa154453b81fb074e01d2188c4b508d50b9e4d8806285bb0e8c16ac07506ca29ba15bc055111e1772081c0c302050a360638fb28487032c90f41038486040a144c4830a6e0ff2141c283018a28a49878f408507040c9878f7084874c3c7a2423581962ba2107c19515cd07960658cb08297032c57741459452040e45782dc80e701cc2de8fd080e7032c5494037806e015403982c1023a1772039c073006e0154081407380e600dc02a82830bba2c0c0a586950289052e1f1800301a6159c1b580d3076e159c5208ce6828b0f8c4864073806e015405d866d0cf201cc8bd40b9968a126a039c6790cda00dc02a913f017200dc1f18041028a052c91880550cf219dc1f1930f00e61e94525414b806e01541f1868f0cb21c642ee4145806e02e40a283e324624c3c0a5867900aa169479183db2351052e33c867700aa29a422f80c708f2413a0a2c6d1017104b606983b703fa339a05cc03700aa02e4081c66d0cf2040a05cc0370172027e02a83e30bba027c58140d78e0e099c27c40b9806e015414180bb017219dc33c8acb21ee3dfc8c2912b23060cb402687a5230245f40a580d2809b00f402640b9806e015405c8456809b1f2c026877b056e0e0c3098af90be2081c2e940b9817200dc02a80c705cd02e601b805508ae00dc14181b701ae02e411985c70b32228c02a866d0cf224243c785dd1606470c883832d0a2e1e948df40d7806e21cc02a866d0cf224242ee83db1e4101ce02a81b70ce619e44da89b707b63c9201ec3e3009a04b415b4037817601cc01b82a70cda00dc33c91b300e60d9c42a4037806e19b401e80410fc900f601b866d142e219c01b866d036e0a0c32f8663019620cc8b3916322d60db428a839d229900de03980370cf219b45be8235236500de01e8073006e083a01ec0d70cda02ec8c580d70cda455c06b867300e600f41cb824303c900f606b820f07be01cc45686730cee0a0c05d81b706e2000c019803d05120a34188814505aa280a188d1f923ea15bc43f428da3ae476416a8144841f083c06bc0d700e600dc11a40d78176035c14684d6807b0f7c001837107e6) (q (ReplayFast.packedGroup 6 0x184c03480a505ba177c055c39912ca24f40338956814b1ecc09f893a80d326344ad8069127d0236055818d048e03dc290830880bf000408980ab00be096c045c65106ca0b5412781b480bf044c05586510002023402f808b04fa06340fe405f87c20f7c089808d0ebe125c05580650ca219541c9803702860f7401d822f00be097c12383a301ee26bc2ac817d09a2139427483d7099e043c46f82050b320294130826b0822426c415907484d7429c415907684c342e4415907a814b25f449c897f12e2254c13d86110149097e32886550726050c15a408d8156194432a83930002496c046825f075607f607c82d48227050c1ef811310220f7c1f0811304ce050c32886550726098401b835f073209ac4b2411385ae0f8c32b865100020f8419382f909820d9416a816b036a0dfc08981fd118a018217cc65707be19541f082f90eee1bcc37685df155d05ae32883650daa0b52089c32705ae00dc1f181430ca200041f0811309820d9416a81b5059a0dfc0b541138cae195417c8777075a1bcc0c28112864f0b5c01b83e302860d7c32886550726195c00083e104ba0b7416a83c107560be43bb856d02ba04fc089893b0dd626344ad8069127e02cc2cb80fd25d905761f1800107c2048c2e6815d026d0b5e32b865505ae0b7419387b285af0d041ef86510caa0f841da85cf0de614ac51184c706f6177c16b82d486830d040a186510caa0e4c225426b84d641ea1a0c65116460d0216ec6510caa0e4c0a1825d05b90c9e32886550726050c41c832708960ed412e83ab05a9112e1f0803706be0f7c133826107750c9e41c83e10286194432a8393006e0d7c1ef8327076a099c1ddc3bb0732032c0e643bb87be0f848399089210e127c848823912c90ed61ef865507c2173c3798615098d0c9e41c83e30286194432a8393006e0f7c12e82d505f226bc6a884f882d70c9c09e893a81ff0f7c00083e1098e273c31d84eb09ca03fa089c3df00020f842b6859d098e18ec27584e5003e03fe02e860902d5022600080ff01ed017e1ef800107c20eac03f80890c3a044c02f84c684fb0f7c1f0826701561d7c000808b0c3a13142728b2507ad097e0a180010156496c04683ab04be1be413e43998732429c25090ae8733129424f90ba860309841ef83e104ce0d7c1ee909b0a320c044b243859aa226b4845432787c60f74526843913250c261f183df0002023407b86190ae1090e1218b208513117c861424f86fe128a123c001074e0ea404541cd87c60f7c1f082670eb225920dfc6752101050e328833282030c249b38101076a073206ac36d010501b6123838500da03541cc814309aa3db20a1c06d01aa0e644e540d5848e0eec1c2406d848e0e1406a879108a22c7c2b1806d0cfe0112036c24b07be197c19481f9013a158c144814300da108c1de867f00ee0d640df818b049d06fe193844b037d08fe32f821d0d2206bc11f440985ea1f0a123c409048e035432d857a8813091c1ccc0d50ce20e62123c409048e114606a801b0c0d0a0e14181c4889b101c24986190c62213221ac65f043a1a444994409848e10d4204418b831604ea129c70503aa0ca421084230cbe0ccc22681cf03520d8c31e848304a61fa403b444d83f20aec31083bd05ea05cc01c44358522015425a8621075d102606a87250c0e0bc42ae439f8806240a152c1d50d1a197c3f9836312910a0e32f81c3074e098c11281b0848f091c14185471ed90a0e065865b1f0d091e7c7853101ab091c08f80d50af9091e12381d50cbe095c1b181b501aa15f412381d504ae197c3f982cf057a06f415287a50d7a195c081c1030505091e0e28a6501fa197c0e1824d048e1bf419280748577197c95783630b4a06c2152c65f073d0a763358149a42e3e1a06ac2b30d16197c0a4805501aa0aec13982a5038e0a74204801b0e45102615d8a650bb50aee1b6868b0cbe052402a83df01aa15fc15d81c70c0a224425e8435081206544018647109a1db417785f50e460b3c4d34435843a169a204c2bb0d1603540e3865f0292070c367843508121db42268a65095d113602a82ef0e4510d615d86050d16197c0a480d50afe10d431c81b50e6e2a2a15dc57f0d16197c15d844d16761b2a226c36d080e1b9c2fc4407914e101a0d7c1d5124606ba15dc2290be90ace1ef865f0576120c2a742a581fa08ac139868b0cbe05242bf82570fe61cfc490845d0902114444840d5854a16cc06a86290baa032c59840d58afa1a2c32f92c1116a000435a82b315ee1134491836300ea06c416780d50e910e7e957860087333e5c06580c51eee18ac7a3435f8c3e3d6c1cc84dd1eaa15147ac84a7070a0d7c7b384ff073d0d7e2ba8f3f07b2187c7ad867306be3d4c30f8f5b0a8a3d6426e8f551ebe16041c280c91e9a2d1c2d085fd1ecd16061af8f53094f187c7ad80c5094e3cfa2bac61f018a3d6a26ec5750c3e3d6c1cc8581109213722c0c5810d721cd22bac61f0ce63d6a1afc61f06bd13fe30f8f5b0a2a09c477288f90c3e15d47ad44a7894e13fa339c0c51e7d160630f87088aeb03247a64487859a17d21fbcc4506650eee152804d006e187c02a865b0776030c2ba43bb806e187c50e865b00aa16021c2c03707763d8a0fcc38504e603f40fc848704560fdc3a046218652108c38281d508421694340818505ea) (ReplayFast.packedGroup 6 0x1d8c17e845282a7066c34081010cba148c03b80ff14d601a4041800b01b60efc1e0834b03161d8c0f087ad0b7e054c0d8419b81b600dc034838482ab061c078414da182037e065908c81b7197406d806907ba029c53282b30576037c4e48a3481bf2b0c0658a2c81b7197442d8a6b1472253c0ea81d30396036c23e8483088e0a941de817d01be0d6409d80ff0542053407940df9472253c0e980db088e0a9423e81d50396055432e833307fe037c97181a10351037e23e84910b86062c06f87ad0d8a2c6a06dca39129e074c0ea81cb02aa197438883ff0d1a0ff40cb860f072220a415286c702fa1e7c09d80db03510636414860e82ab197442d815506521c142118421072207540e980ff054a072c1de817d027618841ac4189928e3cd43378f3882fb0ef41d4840282ab19741ee80a700d221ec337863e8273029c14740698e3e28e432f8068825300b427d41058d9e1b24277864280d304a4034810482530d4441c8b2312164ca41878873147e0cd415c8075027204a41fa413984fe06c2094c0750d1a0d1438185f9003d01a659180370b861a344859329061e21cc38f802701fa08ac51f88f9066a0c7c03a887711c60a2c413805b164a1964094835f1372124c03441058d1a1c7c1a887b28203197421081b8817b01547e28d510d7214d2056c055019d02263358fc680bf01540c7405d936e0aba00fc6930ddd002e0aa802701124c5c05e80890202007c31786170c2a257400581d1257a06d43dd85e12461002e00f861712ba184c2e180890016017c0aa8027044e0d5c488881a803f166405e8089003e26ac01b925d00be04140e8822b044e01742dc85eb0e5222fc48f831905a24c3c0c6818306ca0c8c2f0867f092e014c04c843f117222a40cd8053019642748548ebf001a110202ec10503a2022402e80ad020202f492e85cd00ee29fc16381cb03120d92082c08900ba02b408080bd003e49742f692bd033e173407c87bb14e9017608080bd02aa009c96b805d045617b40d9848a820302240aa8027015e0de402e40bd94c20226005925d00be0554013810501124b5c02e8227046602f42f6863308e2173205ec02702aa022402e800b00be041496b8227046617b41158a3d040e122a044c207017a041402f800b020217b42788a3d091603f404489b0817b0414005925d00be074409c82270466022405e863b0c66081c2e641058112041411189d902fa26c417f81b0820b041416389bc8367009c0aa81b3092201dc0838728836711fc02e84f5032d066e847847b212d002e51e800a831f2c0c26f400b804e063c005819b188a0f42005c18f0112081c92e8155004e1ca44de800b042a087c1108075061e0b2c34287270d6614fa005c9bd0e52022410389d903a205f42f9848b16f61a442d4800b061e1a120cdc18f02aa04140cd833b00ea08541ca89d9119e1d5c32a92f2833704140c78155004e13ec4b680750e7625ba0c7c34715a1063609c808924ba0554013895d09f6061410b80750c76190408282cb09ad027e02a83e3013e4a9426f417d93b213c40e84005800a000a09cc155004e017414381d08203009c0808232807f1e6483d805308c204e401d83df0e1e03147de803f0cc61f2c5288c8301020a1201fc03f139905ae191891882730f7c04c86670f3241fc1b6805303e616843b290828227404c063908682030f1c1de8365059a278a07fca1f033502ae6ba80aa819f1de484340aba166029633590d2813320348588055218e032c84986b921c219a4868408d8cca00cc1a6809503f611a2033c1ff0582077202bc873202d014e0298057216d014e02985510d72019a045c7b71859022600292f280cf24a485e405f804e055416082ff036626f40da831d06ca0d0c48882a280af0154029d0a70cd642e200fc0052461005600a8b17162a1a0c5854015802a32643438c4e802b1a243c3400d851242da002c03b000a19441ee83e3028600dc00681df0bca35c43d3817f0f06007402980570872293418d894d1286260c4af89950bce160c0678100801b194432a8393006e0f8c0a183dd0002001402f800d09821dbc1b282d502d6022c0da8361059a09741bf87890872293402d896712e625844ca8015071e09a404c8942801b017c3288655072600dc0a183df07c200141c5808d06be007c0c2818f07560ea40068b3901fe1bcc1cc81cd12ca26444b5898b0ade1d9c11c90de801b0d7c1f183df0caa0f8447b80eb0c921bcc2b985890732263c4c8896b12821d74006401f80ce007c01b83e30286017c046835f0ca219541c983dd07be00041f0808901ee165c07889af0a4206c400b857100ae014c31786130272150405282dd0de60c041cc897713020f9c4c440a587c60f7432b80010caa0f8415587b3014a25d44c9898512f60f9c3ca408987c20d7c1de83df0caa0bac24c86f30775019e00f80b300be02341e086510caa0e4c01b83e302860f7432b83df00020f8444488f7098e03dc079854d0c5e185417583a1002a005c2a080890f66029407e897b12ea264c245879507ce261200fc03707c6050c02f808d06be195c1ef80010caa0f8400f80f7074e0e8403482670dda13a42638615014a25a44ad8067127d01a61ef865507c21bcc055401f80be01a40848587003d01a647b803707c6050c1af865707be000432a83e10ae2)))) (q (q (ReplayFast.packedGroup 6 0x5fe064901f123619d41b6901282fb19ac80c415f818a25147e54105820a426207fc0ff21990556455909482373bdc0058fc48233046485a80550235054e32f8248829b0efc0a941418d2e07da09fc88b15e504e61de8348826b0e6c29a40a58cf20292099c3bf02f90276330809c824f05fc1064125806e014a08dd0cb216a032c84b86b921c619a486a41198cd6435204ac09508d2194c100411380aa044c56d850282270a9c05ec0c50179041683a8055213a2e3c15380550a2d03fe33390d681f71c140e9839708621dca06dc1a5038a12740e140a784c620640e98a7c80d70f3c1e3822d0f75014630e861b2605011e58e80c70f89002613880088087003c843400988c242d40048043116649041f7851309b614541f690a88087010c809843b0aae125c854818f1aea07c48594009a16a118421b90ad001210f4000859920ee082402888eb11da2084402806b008e1fac7ab814102360c8c68a901280a310dc00090770412118421d843d0b32244c35687b50dae42bc5118602801342b485a8461116622f492f924111ce201440383ef0af2002483b82090fd612a46a386ad045e0e3c36c826d09c21bd433e83b9215e23c447d86930dde21d44438497047a27a420e400988c222cc920880711ce42b485a90ab09be19f4356820503ce0024089400180a6118400080a72152014485a87170c05029e00087190c05000602984610002036c05390a901f6196434b847900b903ee85684610002029c8548ca3113a23a444d88e1087a166428785130cc6026485584df1aea42cc2da90b50f6e1fc433d872e81b7014c230800119d5029e21e85990aae014480990b500660d4c5a1813d11260e1a000c43d0b32000432b83e32152155c0289013216a010c0f38353215a08145a1813d0f6a05043ce86ae80db0c440fc4069822603fc843401380da0ffc0098069006e18a4099888280db004c03480370086057c3bc404380d204fc84340138026172c22c884f08de046432f813900864abc15d86d10396155430e84cd0f5a1afc92b40438026197c09c884f08b2111407d85cb032a27743d640138cbe036c0a68043024e04d400940438086041411485f5014e0a3a021c125008608a4053813902aa01d443e806d00d2095c2694155a55e051a092c139032904160928139020904960a680db024e004a082c19500871a3463f81250086041406585f50f79049603480a7008628b4082c069014e06dc3468133020a1b2c51a879114ca06bc1a24105836e04cc03481191469010e03480a7036e1a343e886cf0232010c0928a34808701a41e3868d0fa21b3c05380431459029e09c814d01b61a34053871702aa0f8408241958396062e1718ab8820b08a43e8833f020904e611281d30361010e06d814d032a0ffc34681390576054c02187cf091a18cc63f8571081104e609c80c307e5053632f80690016009c11580fd04e60ecc3dd81d303960534169815b09f61a720afc041019604cc338866b219e43043d280a482671a3409283df02661c5c5224133824a01b402a837c80db01b408cc3df25e6197c2bf80db0d1a101c2728119079208a43e8833f0d92111c1b686430f59046606d83df25e604642bf8407047e1f0409980350b96068c1b683c3027a0a0c2ad81d3039504ce20384e507be065442685f5261e282a08cc57f07be000c15d8035005a0ef42fa844c80db0f7c56e86290afe036c42781330016000c15d802d07820d2c4a7806d016e057c0d2818b023219a402a829b00aa032c8e98f2d08c2025c4f8829513ed046602a800f0231062e02a89d70cd216ea0afc3bd0cbe4b142fa87908267197c1ef8add049601a43468133028e06bc36792c50fa22c3c3d0879f02761e440be8344828f08a42bf8593038a07541cf4125827e051c092815f05760d2c0a6865f255e0f041de815507661e6c01a858a82bf049415d818b0336172c0af818683370d2c3d6418b8d8a1b044279257030f2a248d3414d8d1a0532092c125030e04d634687110f9a089458f8134830f04941148225086e051c15d8155051e057e1a5868d256a495c36087010f561eb432b85c32475055617281c503aa054c3f941258cbe10dc092803b028e0aec06d834b008606d434681550cb21e7c0c281a901b204ea0aad2af07660f041de80010b15054e38b82f70d79051e09c89c8820b04143d8413981b60ec2021c65f0d1a04143d640138026010c3e5820e824b036c034868d024a3c5c32f80fd04e60ecc3dd81d303960534005802705a6056c2f74125828e116c09c80cb02a6002c06d865f024a0ecc7fb91b9087246cc3f0840b0a3619a44bc80a72375054e0098513079a267a0a6c7110f9a1eaa0a3c14d02731894350814707c61fb409c414d80d2002c021868d0cbe09cc36787bb0fa20b4a09fc3ed0b890496646862d0b0a197c06d80690016009c115827313b61eec25d854902be0b4a07fc00b24d102961ff8d750149036e59e803700d2036c07f866b029904060cb817908fa124207fc0db006e03fc8548069171103fe0cd86810cba148c0808077030e054c0cd868102021974291807701b618a407f833f024a01d40ce88a107e904960cd868102021974291807700161ccc19285e502a903fe0cd81010cba148c07f813f024a066c080865d0a4603fc09d815301b601a43148a6b0106) (q (ReplayFast.packedGroup 6 0x1767ec866b0cd23f547ed82bf05e10136016804d073a41e2026c0c90099015631585d6809b00dc8064045865a0cc4807402d80aa00b402e809e805b0114077802d006e01740564045806e00b402e805f0da2011468c80ad0e42013202ec19300b9022601381d503a61fcc1b2815b0db901764e0805500ba00b451a405d9382017203ac6150989017e016808900aa270c03a805e811319c402a818f00ea19ac016916480eb01540f7828e80d3119c10486a50826226c1f58865022d019e497803880bb00b4516404d80aa034c04f40478fe61dba01ec24504aa01d2016c02d009a00f4020804708aa0292023c04d006e011c01e80a9024a0f8c016930f06be023408c849f0016030c033805d065a022403482091011023602a862d0ace02aa044d2ab011a1e4a033c03320ea019c777405d8082013401e805f0f4a0292026c03d00aa011c054802d07c64c3c19580410666017433a800b0f362cac3358fa31e723b8c24f810a807b011c016804100aa022419592af007a1804147403d808200b40448333008e017401e80550656002c0548095009a02e42fa82cd02ae06d407382050a26035c19681eb0f3621a49a480d9237e0d3c8e140d98cd2460c0bb8ed881af00cc02a841e81730254019869f07c619644a781d3017206d416687f3000a06140d4877301ee0364284813a81730f8c987800b0066069431a8cd31032038407381c701d2141c09d4095866601741f1930f0016015438e85b10fda04542718077012a074c49b4089808e00b401e800b015200dc020803300aa04948558ef5013241dc04490ad0cce02e485787ed2169022601b80552156010433390af0f4a02aa016c047006e030c02a802d1f86346432d872c805b00dc0618089018629e4023802d0cb62322054c047006a29e2023c0d70cd6011c0548105153609bc239852d147605a40bc84490b2a154c2b0846c820b031c82080a9008221e4063906d00660a4402580a907c6000c018820701ae00dc02080c700aa40648148eed1ea20ccc1968ebb0816069c338809713ea0dcc83340478522041402340a981ae00dc06180c70e9a02a47d5819306b902a606b8041018e044c01b80a908aa053a054c037202202a438c814e815300dc1f18671203a02a480d845f08f2053a089c19301ae031c46b81058cd6035e01b80c700aa404c0c98a24813f177405540698186031c03440678066118423c81be809b00dc08c80550656013447e405d80aa0f8c54d852d02f213b42198121118e297a026c32b0cea2cda022c6630e26147c02285f50fda0f1c1678193078a23040da40458a3e0494022804d006e14040cd8055015611e422f85a2809b223c50e8037033d011633187ed009900ce01b8000805f030c564402988620ab2003c0db0e9d001617182f500e900060028001005200bc003814500660b64445867125ba21aa003c0550052001400080450dca001a022c055005e030c0028744805f00a40028001005e011402a8a5d028901160008005005200bc2c686e5145a0a32017c001005200143e48193027e199c564402980020bbc51b8172800f0a343358046800b000451980070052001410d802f0dba058402282c711e5011610d800111b606b432682310fe5001e0008045005e001a022c62b0001001e000809f11ea000400380d7008a0ef410c88ad05761f2c02e82fb08ea08dc3b8405d80ba0ebc269405d8c9a01740004045808a058c0008a3311e500be0179334808b000451982c7059a23ca003c3e3266a000c0338033000228cc1b8821d0cbe274415d86db000e1eec19e804504060e8422140d78002193c04fc8d107a1019e02a800107c64cd432d8067051d025624780b70816035a033c0010d2e0176126840e800f000410e865f13a210d43dd81528003000408284d500b90006000800709ed0176003805d09ee000202ec05d000203240be405d80ce0f7404f803b266a09dc02e8141012a04160658779000102561e7809480bb00041b880530132019c1ee8733266a0d7c24f80c507fe041408c85a1087e032c45c88a9022611ec338805d06463f2c4cd909082273f241b3908e820b000403383dd0e664cd4332803307fe1064109826502720172033c0c50196019c7e083672109019e1b88053013e02640008007140219d42cc85a102320ac400981e706a6118c033409f818a043c00080698cd601a2046c45f0b5e002c7e44069833a3f1a033c7db02a9002660490c8800300041ef80070012019c0898fc5054e4cbc2814067800200241ef800700ce3f14064932f1f55019e3328293000e0fc42814009818a03341ef80070a5e4cbc80b4001800e42a46b98067011a01a484c837100a6002c77a846100121f2c10285e911660002046c009000e42a41628b8880d3001c854800902562e22033c0070a15002600390a91256078c1b88053000e42a404c80671dea00241f8810480131454004400780aa027c00380671de9001e01d8069013e015409687210cca0f4c0038fc3057a023429b412d80d2027c02a9087018e0fc480940d38ace0edc2c7812c80d301a42cc80d3033f0154055406980aa027c84c80691dea0dc40298aad0a260edc0554069813e0154033c06700d1067677c800b2031027e02a809f111e02aa04fc055015619ac38c908d0082027a0cdc41b21090656854836d084d) (ReplayFast.packedGroup 6 0x44c43338a66809b00fc022801b0076010c027803f036e000496e808d06da00e4022862b0a5217d453282cd02ae013415d80e1119a1724426820908ce03b42f481c710c21f8a046c03f0c56010c269803f008a006a045c02d10e1013e01f8045110a18ac00d84d2808700b401f80450086006c0ba404d859a055c0734043805a00fc022888500760a4406a8af7016e0db40658041001e3b748e98f93255e17d48c58461012e18041668a71091e47ac4f882950fd500fe01b802d00660114066804d20f2010c01f89fc808700cc026804306da41fc3338812809b00b402780cd009a140c0058b9702350136016804d0116014c2308043009e044405286c2811700b4027808d21160324045408d819600b4063805680f71c7c38a811905c20262027c0430d7200b402782810d86002c06487fa809f010c027805306da019c03d887302fd01ee021804f00a60db4160804d0e36266c09780ff064610ba033c02d084d013e01684d501320b04026804f0cbe0f642fb811905c21b0a027c02d009a0b04027890b0bb20c8c21785d0809f00b426a80990582013408c82e1218610bc191899b0d8501360228037130e00dc022804d210a1ae4021404d808a032c01680372139010e021866d0cf2013489f80cb008619b433c802d2365010e02580430cd6013406f4043805a010c026c963013d0116016804d008a226405d8665084a0254021c04321550136022889901760ffc335804b012a037a022c02d009a199495780450176000402780670c6e0a3c04685f50c0228ec16686fd16360e5c1798d7b040a039c07085390a66026c0e380e900f600e4048877f0276007c09885aa80f701ec25685108137199414785f50dfa35ec2be822f037a07a4434886110424934473809b0d2a12b4375409b805a199414785f50dfa07243cd8091085203dc0b8809b013a10340cb845b014e3b5c5598f20814f19a433e86ad2395027604e86691e4e01bc76c409d9dae01bc790409b964e19d433588ef2401024631982790c1d02360278067051e013402287431502096439c8665255e02ec00080050c020b3458d82f301c22794073859101d20244261816d1239019e016804f008a013404383dd1262019c9878aed108602340168a530cce03248d940878cca02ec000853d013a0c4a033c02d00ce0134498804f0cca4abc02280bb00020f74108809b081a02a42d6811f15560c0c0e4822f086618ec27984ed09ce247c05c82bb014e0c2c18b830d010e1a542f14087805a28ec332835b007204ec0b880870cd602ac056806f01a102b60168576810f00b404380ad0ba601be04b80110d4e01ba05cc91f023e19941de81a9029a0f6c3eb80dd0ca61b1c1168b1a81530bec026409b809a0bec0168067009a065c0bc853308da02ec00080450cca040418b85390a76116c08f8a3b061600e4054809b0efe053407280a6813703ac04d40ad805a0522054c02d009a047c11780bb00020114498804f10020b341c4820501520a74055c02d030102a601680a90cd6034405581e910d220849268ab31dd63caa055c02d169902a60168087150600b40f4886910422acc2e94087805a16f47614067809e013433292af0c6618c4219830504220bec2b68774809f013402280bb00024b740278067010e00e4054856900a22372054c08706521084332852300da2e52043c3dd261e12e2033c04d0e0a074c19484210cca4b7403380a9097e06640438491123a071c2fd80e7059a0012054c02d00ce013c02683290842199429192dd008a02ec000803900da12f414b80cb0c56134a036c4cb00ee12440ac848701cd019e027804d0652108433285230e0a4b7402280bb00024c0c322807709221a0450f891f01f617ec07380e3059a03ac3f9813b00cd013e19484210cca148c11d93030ad61244236891e809b0134332806d06da08ec5ca83f4809b01b405d804500021994026884905820fd43f381aa809b02ec027804d014b032c441404d80da02ec0298045009e032c778804d10663af4425908f172a1fd424b89e906bd01b605d804f00da0256424809e809b02ec00083e5009a41ca045c873201d01b606580ce809f00b405d86c3218200b405d8849001e422a025c02d09f1011633283dd009e06ec04a8045061a1c5c23b818e808b025442480bb009e06ec04c806d0cca03e400581190faa0114105802b25ba063a022c02d0002012c091893b008a0294806907d065e022a052c02d065a032c61687b721850116016893b024600040229072812b00b405d804f0376026403686650016000404f87990d860fd44d584250b820db4242862f097a14ec04a8119024624ec065804505820f4c42f86531af6210437740458002012c0228c2d0f6e423a04ac693105d023606487bc809f015451081f91132199407c800b017600041ee85f5040e013c14785ad100211d43f9856d029a023423f891f032e05bc27a8063040a02545138a58812b02545028186812b00b442180c90f7a46e48de855f150a232c8da408d8342125202ac66501f21c142e087f3090a04cc2b581da809b033402680bb109218ac3cc404d886e00fc33c867721ee1ae487f403f807e3f4c3159074807f0154026803f00ba3ef201fc00b0c56286c777803f20ed01560168fd700aa41e44988a5a80ab00b4509404d805a0154026405f8c56))) (q (ReplayFast.packedGroup 6 0xb417d82ef001a002c0008003028a02d40da804109a500360168001001a00761778144802b008c0228188801b00341bb838302510036005818b000600f426482ef005a00040a2400b896e002c49783d4801700b49188047031600040a2923101b61d0c02384b7040e007401480150016004c00f8133001a252a00ec0250ee6071c01e837f00b601f409b4015896e036c0d88743004a081c0de8029002a49644a580af0fe60dfc0308ae10279005625b923101b606c4012801506fe016c03f8136802b48c432a89ab040e1fcc021813311a602bc03a93228007000c368805f0101000e01680330002049c21c817b0afe050c00181d7129e00541c680170c9a49cc999807901da04240408ad32606020c1b688730966113c200883d06aa215c0b385ff00ed005e0bd876905a6183200ac02d024e00040bd857f0872050c00181d71576005c0fa8021046e02cc02480b125da0ecc02083a5002a2b2200bc14325e600740598017085618c42c389ce803b050c97981d7003a165421584ab0c7649cc999885d074e0d94597859b00c5015e2f280790d45014e000802d0012090c01685470a0a0c542a3866916690116442804e80631d1c169401f963e1aea006d3230c2a0572005c02d0cbe08ac3dd83b30016009c1398013011a0b4c987837506fe04f403089d50fa60f2a004c009000200b428e4009801200040068037004602f4027400d806e0464018802d00ba00dc029808107be00040228fc521162c8c38f8add2186003402b8ef7091e082400f82c311b229c457e401f80ba00cc01690c31dee08240008a4308722b143ad8b4b092e1bd436b92f5003e431202bc02d006e030447c9016806300dc08c8081006601740168037040e3bdc02b8ebf06da2e94018803506be1d6480b8097018e09d404c908a80af00b401b8057040e3bda02bc02d006e015c01680370c1600b401b8067219201ec33a804e8133430c1ec852e80f7017401680370da20d7c1b690c5218221bc18f90c280cf017401680370da20d7c17690c3218221bc33590c506da013a004c067005a00dc004812500460652033c00100120494011804f06da00dc0af4009806e00240338001018a3b9c011804f019223e47d540678b42000401b80c505c209c450c800f1f7e026428988b900f60b0c18388a902d60aa2004c02d000200dc7e28527005a00dc0008009149a00b401b80090132026c32f8023009e0f7c03387310d85026e0168001006e3f1421b90c3001a1edc6b3889b113a238447486ab0e5e19ec8604009805a00dc161811d00110176019805c80bf05ec041405d805a017402f804d21d5017e016805d006e41e42a38a5a800f1c14194809b039e0754210805f03522ad43f982cf16361224003836900a215ac079409b80aa021a04ac70503aa074c33f80290ee610b2039c2ef0be1017601b80010ade00b400080730002031402e40918002031409a40818046013e01b804f010200047e14081805a00dc2e3804f8102013c04a80c5012102560278547000219a445b40918c563fe2023c6510cae011c1748996809f00b4026804f0a8e44f2046c0fd04e607542db408b944207e2023c2df07aa0af40234081805a0004435406986c6207c15b405fa5d216b40e7859e809f00b40118a46809b030c007c02d0002032c0079002808b00dc022404b87c22402022c001019600b44d6403f805a126a01dd0070186457a011c0230cd619e40008905004619ac33a80010076402c2a3881c80770314011c02d000219ac801867907fe012c5618547005d000601f8023007619d4335808d00023b244988ee2800300b401f803b009e000449880c915850006022808d007619ac338804f009a00fc0db800122ca43b47868a6500d20aec8b14045805a00ec027810f008a022c503403b805a013c01d808100be293a046c0c7009d0206064804f805a013c007802d010200ec292804e810300b43358081011a416443991d2811b032c0274081805a023433580230102013c04a829b005a19ac20980cb1fd2205a046c04f011a024204ac02d009a19ac4e2804e812300b4586408d805a00fc011804d009e02d41d74081809e02040168045007620da040c02d009e011433589d6809f011402780810cd644c4045c03f008a24c45964081807600fc022912b12622452027c04d004600ec01f804f00be3c1c8168ec3010244fc333914310e62bb42d6913b1eda07242864081807628d202fc62b007d013e01f86750cd6013c335804d004600ec01f80450c5621cc20a8a2d229a2684786881715da1ba2027d033126241aa026c02d0016008c01f8045009a0ef414f82cd01f2058411385db020e12dc07381ad0a7e18ec2f982e6809b00fc315803b0bea210c06380c90115010e918803d048e071a011c03b007e0114939933300460e9c0218365165e0b340ec4043807e27bc1fb403b805a00ec01f862b008615dc0168669007e010c022862b0076006c0078f14808728c401680430cd2002c022803f0c560134064801b22bd0136315801b2075010e016803f001618ac5188338807700b401f81b70002033401d805f169a19a401f81b700020334022803b00be010c00d90f2808700b4007403b807600fc0db8001008a010c02681d702f60ccc93993330afe020c06a8081125a08bc41e8325093200842068aa30ea6) (q (ReplayFast.packedGroup 5 0x794515400b800a002c0a3800d08fa120c0078b3302f1003e01680050cca152c9788543092a0c82006c02d031a247a005c66516361eec00583810061002e01986650f7600142358b1b14760fec22b80f50c36028c01c80130d9a120c23e80770b0e1252002c023009e0ca4005866506661c140de874307ba48c425880bf07d21a6451d808508460dbc25f800502a20b340b2849101cd002e177800100160bec01d803e8017002c7b986690141002e02e8033005a02040078705037a0ca400c92dd001a1b4c11c8391001600e400a8011229a3c2404b89eb15ca1bdc310914e8023017400a8081001a002c11c86d30e0a0724194840d0942249c04b86270021005600686650666023a005c3dd25e60154005400d805a0f7400692f309b20204194870500aa073c0e9808b0e1a0f7497981bd0cca0ccc37884bd0d32273a006c015001a006c040800f0e0a0724194840d0cca0ccc00e916d1d9645442328240803b00cc040870503a61c3496e800f007206f40e483290842108c2068665012a0ccc3788497026212f4036836b027605c417d801d012e00443538070803b214c764400d806600b404092dd001e00e438281d503a61994009801d001a225416487230d6e0bdc034401b8066020496e800f00721c140de81d30652108421182050036004c366848300ee007422386b10bbe214200ec081001e094c96e401b80660174016808125ba003c01c8705037a074c194842108461c3400a820922b245b437880c5097a01b47f3401585f628aa007c05d0e0a0724194840d25ba199419983ff06da00d4015839105b62aa4007801b04120054788401b805a188c8ac401580ba0824483400f80ba003c5dd8863102a023c0088906801f00b41fc8a8c801300b411a864a80070024001801b00020054177802d001e3f8a00dc2ef002a030c17d8020802b0bbc062800101960bec54a8fec801700b400e40038016014c0048001000607140e481d5004a02040e3890300a2006c1178171075606440448029005e00540a5841700de2e72017c02f007719a400a402f805a00ea014c04d0ba900960008003038a0754040890300a204cc20183370321007e3358015805a00bc411400d96321e42005c05d0012014c00687390016062c00080030102071c3a1822f007a007c2a38251057a0a8c3298323053207b4202882d0029007e01686e302890036005818b00060004006801f059e00f4012802d00660b3c161814505ea17d40c1890f01262ca44d187e909d6012c2624025805a003400f82c300ca00041ef8102803f0bbc006818b00020b4c1ba801e804300b42b2401f86fe04a40168144801b) (ReplayFast.packedGroup 3 0x23009e000401b80090006001435c8006801300b400180050d8600140484007805a0e12002c0050012001c02740098012001426a801e801300144f9853d0f960b44043805901cd00160008a3b0012002c5108899000a009c0e281c709fa073c57d8178801700140ea81c100660f1c1e783bf144217d41314009800a19940048a3b03ae015c00b4009806600b4002866507ba002c035800d032e247c206830310522bec004400d805a00340bc88290be6003a006c0330cca002c035800507ba103418184ed021a002621980f1038a071c04a859f02e2100c0e4822f00e600b4081800900de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40233 : (runProg 6 (evenMask 217) (s40233,get4 s40233 0) p40233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h75 h82 h116 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s40233 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3320,(R Z7266 u116 116),(R u65 Z30 65)⟩,⟨(R Z1093 u81 81),(R Z4858 u127 127),(R Z7835 u116 116),(R Z1093 u81 81)⟩,⟨(R u51 Z1771 51),Z5702,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2402 48),Z6488,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z336,Z3575,Z7576,Z336⟩,⟨(R u96 Z1235 96),(R Z5156 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1966,Z5814,Z1966,Z1966⟩,⟨(R u51 Z2638 51),Z6636,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z591,Z3847,Z7651,Z591⟩,⟨(R u32 Z1419 32),Z5369,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6044,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2869,Z6975,Z2869,Z2869⟩⟩,⟨⟨(R Z749 u11 11),Z4592,Z7738,(R Z749 u11 11)⟩,⟨(R u96 Z1558 96),(R Z5520 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),Z6232,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3074,Z7130,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3378,Z7422,(R (R Z190 u66 66) u67 67)⟩,⟨Z1131,(R Z4902 u127 127),Z1131,Z1131⟩,⟨Z1845,Z5728,Z1845,Z1845⟩,⟨(R u48 Z2457 48),Z6524,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z365,Z3641,Z7593,Z365⟩,⟨Z1293,(R Z5192 u127 127),Z1293,Z1293⟩,⟨Z1993,(R Z5851 u127 127),Z1993,Z1993⟩,⟨Z2734,Z6676,Z2734,Z2734⟩⟩,⟨⟨Z634,Z3876,(R Z7677 u116 116),Z634⟩,⟨(R u96 Z1458 96),Z5412,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2162,Z6086,Z2162,Z2162⟩,⟨(R u113 Z2939 113),(R Z7003 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4720 u127 127),Z7764,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1599 96),(R Z5550 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,(R Z6328 u116 116),Z2312,Z2312⟩,⟨Z3138,(R Z7160 u116 116),Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z263,Z3451,(R Z7447 u116 116),Z263⟩,⟨Z1177,Z5049,Z1177,Z1177⟩,⟨Z1899,Z5758,Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z6564,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3677,(R Z7612 u116 116),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u82 Z1341 82),Z5264,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2022,Z5879,Z2022,Z2022⟩,⟨Z2775,Z6829,Z2775,Z2775⟩⟩,⟨⟨Z671,Z4092,Z7700,Z671⟩,⟨Z1503,Z5460,Z1503,Z1503⟩,⟨Z2184,Z6134,Z2184,Z2184⟩,⟨Z2987,Z7042,Z2987,Z2987⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4769,(R Z7783 u116 116),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1645 96),Z5579,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,Z6414,Z2335,Z2335⟩,⟨Z3176,Z7217,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3517,Z7472,(R Z298 u66 66)⟩,⟨Z1197,Z5093,Z1197,Z1197⟩,⟨Z1931,(R Z5787 u127 127),Z1931,Z1931⟩,⟨(R u113 Z2556 113),Z6596,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3761,Z7630,(R (R Z506 u66 66) u73 73)⟩,⟨(R u75 Z1389 75),Z5304,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2048 48),Z5994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2804 51),(R Z6870 u116 116),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z714,Z4344,Z7717,Z714⟩,⟨Z1519,Z5494,Z1519,Z1519⟩,⟨(R u75 Z2228 75),Z6182,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3009,Z7103,Z3009,Z3009⟩⟩,⟨⟨(R Z1040 u116 116),(R Z4812 u127 127),(R Z7805 u116 116),(R Z1040 u116 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5646 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2360 48),Z6448,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3224,Z7240,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3333,(R Z7279 u116 116),Z159⟩,⟨Z1105,Z4868,(R Z7840 u116 116),Z1105⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5707 u127 127),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),Z6498,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z346,Z3614,Z7580,Z346⟩,⟨(R u96 Z1242 96),Z5163,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1970,(R Z5831 u127 127),Z1970,Z1970⟩,⟨Z2648,Z6644,Z2648,Z2648⟩⟩,⟨⟨(R u75 Z600 75),Z3860,Z7655,(R u75 Z600 75)⟩,⟨(R u32 Z1430 32),Z5373,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2121,Z6058,Z2121,Z2121⟩,⟨Z2890,Z6984,Z2890,Z2890⟩⟩,⟨⟨Z764,Z4624,(R Z7742 u116 116),Z764⟩,⟨Z1570,Z5526,Z1570,Z1570⟩,⟨(R u112 Z2274 112),Z6304,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3100 u116 116),(R Z7139 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3392,(R Z7428 u116 116),(R u65 Z226 65)⟩,⟨(R u82 Z1139 82),Z4932,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R u48 Z2465 48),Z6534,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z379,Z3653,Z7598,Z379⟩,⟨(R (R Z1305 u73 73) u81 81),Z5214,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2002,(R Z5861 u127 127),Z2002,Z2002⟩,⟨Z2754,Z6692,Z2754,Z2754⟩⟩,⟨⟨Z648,Z3880,Z7687,Z648⟩,⟨Z1481,(R Z5416 u127 127),Z1481,Z1481⟩,⟨Z2169,Z6096,Z2169,Z2169⟩,⟨Z2959,Z7009,Z2959,Z2959⟩⟩,⟨⟨(R u82 Z924 82),Z4740,Z7771,(R u82 Z924 82)⟩,⟨(R u96 Z1604 96),Z5559,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2317,Z6336,Z2317,Z2317⟩,⟨(R Z3152 u127 127),Z7170,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩⟩,⟨⟨⟨Z276,Z3456,Z7454,Z276⟩,⟨Z1185,Z5054,Z1185,Z1185⟩,⟨Z1906,(R Z5767 u127 127),Z1906,Z1906⟩,⟨(R u112 Z2485 112),Z6574,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3703,Z7616,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u82 Z1348 82),Z5269,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2026,Z5938,Z2026,Z2026⟩,⟨Z2782,(R Z6833 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z679,Z4152,Z7704,Z679⟩,⟨Z1507,Z5473,Z1507,Z1507⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨Z2992,Z7050,Z2992,Z2992⟩⟩,⟨⟨Z989,Z4776,Z7787,Z989⟩,⟨(R u96 Z1649 96),(R Z5583 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2340,Z6422,Z2340,Z2340⟩,⟨Z3182,Z7222,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z309,Z3524,(R Z7476 u116 116),Z309⟩,⟨(R u32 Z1203 32),Z5104,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1945,Z5794,Z1945,Z1945⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6610,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R u75 Z544 75),Z3813,Z7635,(R u75 Z544 75)⟩,⟨Z1397,Z5308,Z1397,Z1397⟩,⟨(R u112 Z2064 112),Z6010,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2829,Z6906,Z2829,Z2829⟩⟩,⟨⟨Z719,Z4404,(R Z7721 u116 116),Z719⟩,⟨(R u32 Z1523 32),Z5499,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2232,Z6198,Z2232,Z2232⟩,⟨Z3029,Z7108,Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4821,Z7813,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5651 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2364 48),Z6456,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,Z7244,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3341,Z7413,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1121 u18 18),Z4878,Z7852,(R Z1121 u18 18)⟩,⟨Z1821,Z5714,Z1821,Z1821⟩,⟨(R u48 Z2411 48),Z6506,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3618,Z7584,(R Z351 u67 67)⟩,⟨Z1254,Z5176,Z1254,Z1254⟩,⟨Z1974,(R Z5836 u127 127),Z1974,Z1974⟩,⟨(R u113 Z2714 113),(R Z6656 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u9 Z619 9),Z3866,Z7660,(R u9 Z619 9)⟩,⟨(R u96 Z1444 96),Z5388,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2135 u73 73),Z6066,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2924 113),Z6988,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z774,(R Z4648 u127 127),Z7752,Z774⟩,⟨(R u32 Z1575 32),Z5534,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z6312,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3397,Z7437,(R u65 Z233 65)⟩,⟨Z1149,(R Z5001 u127 127),Z1149,Z1149⟩,⟨(R Z1868 u116 116),Z5747,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2473 112),Z6544,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z391,Z3660,Z7602,Z391⟩,⟨Z1317,Z5225,Z1317,Z1317⟩,⟨Z2010,(R Z5865 u127 127),Z2010,Z2010⟩,⟨Z2763,Z6708,Z2763,Z2763⟩⟩,⟨⟨Z658,Z3884,(R Z7691 u116 116),Z658⟩,⟨Z1486,Z5427,Z1486,Z1486⟩,⟨Z2176,Z6104,Z2176,Z2176⟩,⟨(R (R Z2970 u50 50) u57 57),Z7018,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4753,Z7775,(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u32 Z1628 32),Z5564,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2327,Z6344,Z2327,Z2327⟩,⟨Z3156,Z7192,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z283,Z3463,Z7460,Z283⟩,⟨Z1189,Z5059,Z1189,Z1189⟩,⟨Z1913,Z5772,Z1913,Z1913⟩,⟨(R u113 Z2509 113),(R Z6579 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u9 Z466 9),Z3712,(R Z7620 u116 116),(R u9 Z466 9)⟩,⟨(R u82 Z1353 82),Z5281,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨Z2786,Z6841,Z2786,Z2786⟩⟩,⟨⟨Z695,(R Z4188 u127 127),Z7708,Z695⟩,⟨Z1511,Z5477,Z1511,Z1511⟩,⟨Z2203,Z6152,Z2203,Z2203⟩,⟨Z2996,(R Z7076 u116 116),Z2996,Z2996⟩⟩,⟨⟨(R Z1015 u18 18),Z4800,Z7796,(R Z1015 u18 18)⟩,⟨(R u96 Z1653 96),Z5589,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2344,Z6430,Z2344,Z2344⟩,⟨Z3193,Z7227,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3531,Z7484,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z5111,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1954,Z5803,Z1954,Z1954⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6618,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3826,Z7640,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1401,(R Z5312 u127 127),Z1401,Z1401⟩,⟨(R u112 Z2071 112),Z6020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6960,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨Z724,Z4516,Z7726,Z724⟩,⟨(R u32 Z1534 32),Z5504,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z6208,Z2236,Z2236⟩,⟨(R (R Z3047 u115 115) u127 127),Z7121,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z1071,Z4829,(R Z7821 u116 116),Z1071⟩,⟨Z1749,(R Z5662 u127 127),Z1749,Z1749⟩,⟨(R u112 Z2378 112),Z6464,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7251 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3359,(R Z7417 u116 116),Z186⟩,⟨(R u82 Z1126 82),Z4896,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1839,Z5721,Z1839,Z1839⟩,⟨(R u112 Z2432 112),Z6514,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z356,Z3633,Z7588,Z356⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z5186 u127 127),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z1978,Z5847,Z1978,Z1978⟩,⟨(R u113 Z2724 113),(R Z6666 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u9 Z625 9),Z3871,Z7671,(R u9 Z625 9)⟩,⟨(R u96 Z1451 96),Z5401,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2146,Z6076,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z6994,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4696,(R Z7756 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5540,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z6320,Z2295,Z2295⟩,⟨Z3121,Z7155,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z244,Z3434,Z7441,Z244⟩,⟨Z1164,Z5012,Z1164,Z1164⟩,⟨Z1873,(R Z5751 u127 127),Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6554,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z401,Z3666,(R Z7606 u116 116),Z401⟩,⟨(R u82 Z1335 82),Z5242,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2017,Z5869,Z2017,Z2017⟩,⟨Z2770,Z6784,Z2770,Z2770⟩⟩,⟨⟨(R Z666 u73 73),Z4012,Z7696,(R Z666 u73 73)⟩,⟨Z1499,(R Z5453 u127 127),Z1499,Z1499⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨Z2982,(R Z7025 u116 116),Z2982,Z2982⟩⟩,⟨⟨Z941,Z4760,Z7779,Z941⟩,⟨(R u32 Z1636 32),(R Z5571 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2331,Z6404,Z2331,Z2331⟩,⟨Z3165,Z7199,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z293,Z3500,(R Z7468 u116 116),Z293⟩,⟨Z1193,(R Z5072 u127 127),Z1193,Z1193⟩,⟨Z1923,(R Z5782 u127 127),Z1923,Z1923⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6586,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z497,Z3756,Z7624,Z497⟩,⟨(R Z1381 u11 11),Z5288,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u48 Z2041 48),Z5982,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z2794 51),Z6854,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z704,Z4228,Z7713,Z704⟩,⟨Z1515,Z5483,Z1515,Z1515⟩,⟨Z2223,Z6162,Z2223,Z2223⟩,⟨(R u51 Z3004 51),Z7099,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z1021,Z4805,Z7801,Z1021⟩,⟨(R u96 Z1657 96),Z5612,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2349 48),Z6440,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,(R Z7232 u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z329,Z3559,Z7571,Z329⟩,⟨(R u32 Z1219 32),Z5143,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1958,(R Z5810 u127 127),Z1958,Z1958⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6626,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z565,Z3830,Z7645,Z565⟩,⟨(R u75 Z1405 75),(R Z5339 u127 127),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2079,Z6030,Z2079,Z2079⟩,⟨Z2853,(R Z6965 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R Z745 u11 11),Z4564,Z7734,(R Z745 u11 11)⟩,⟨(R u96 Z1548 96),(R Z5508 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),Z6220,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3054,Z7125,Z3054,Z3054⟩⟩,⟨⟨Z1082,Z4851,Z7828,Z1082⟩,⟨(R Z1761 u66 66),(R Z5692 u127 127),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2388 112),Z6476,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7259 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3326,(R Z7272 u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1094 u81 81),Z4859,(R Z7836 u116 116),(R Z1094 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5704 u127 127),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2403 48),Z6492,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z340,Z3578,Z7577,Z340⟩,⟨(R u96 Z1236 96),Z5158,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1967,(R Z5815 u127 127),Z1967,Z1967⟩,⟨Z2645,Z6638,Z2645,Z2645⟩⟩,⟨⟨(R u75 Z593 75),Z3848,Z7652,(R u75 Z593 75)⟩,⟨(R u32 Z1420 32),Z5370,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2110,Z6050,Z2110,Z2110⟩,⟨Z2870,Z6980,Z2870,Z2870⟩⟩,⟨⟨(R u75 Z761 75),Z4596,Z7739,(R u75 Z761 75)⟩,⟨(R u96 Z1559 96),Z5521,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z6298,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,(R Z7131 u116 116),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3380,Z7423,(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 Z1133 82),(R Z4903 u127 127),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1846,Z5730,Z1846,Z1846⟩,⟨(R u48 Z2458 48),Z6526,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z375,Z3642,Z7594,Z375⟩,⟨(R (R Z1301 u73 73) u81 81),Z5203,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1995,(R Z5852 u127 127),Z1995,Z1995⟩,⟨Z2748,Z6680,Z2748,Z2748⟩⟩,⟨⟨(R u9 Z637 9),Z3877,Z7680,(R u9 Z637 9)⟩,⟨Z1466,Z5413,Z1466,Z1466⟩,⟨Z2164,Z6088,Z2164,Z2164⟩,⟨Z2942,Z7004,Z2942,Z2942⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4728 u127 127),Z7766,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1600 96),Z5551,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z6330,Z2313,Z2313⟩,⟨Z3141,(R Z7161 u116 116),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z267,Z3452,Z7451,Z267⟩,⟨Z1178,(R Z5050 u127 127),Z1178,Z1178⟩,⟨Z1900,Z5759,Z1900,Z1900⟩,⟨(R u112 Z2482 112),Z6568,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3680,Z7613,(R u9 (R u1 Z414 1) 9)⟩,⟨(R u82 Z1342 82),Z5266,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2023,Z5895,Z2023,Z2023⟩,⟨Z2776,Z6830,Z2776,Z2776⟩⟩,⟨⟨Z676,Z4096,Z7701,Z676⟩,⟨Z1504,Z5462,Z1504,Z1504⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨Z2988,Z7044,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4773,(R Z7784 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1646 96),(R Z5580 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2337,Z6416,Z2337,Z2337⟩,⟨Z3179,Z7218,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3519,Z7473,(R Z299 u66 66)⟩,⟨Z1198,Z5097,Z1198,Z1198⟩,⟨Z1932,(R Z5788 u127 127),Z1932,Z1932⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6600,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3763,Z7632,(R (R Z507 u66 66) u73 73)⟩,⟨(R u75 Z1394 75),Z5305,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2050 48),Z5996,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2805 51),(R Z6872 u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z715,Z4384,(R Z7718 u116 116),Z715⟩,⟨(R u32 Z1520 32),Z5495,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,Z6184,Z2229,Z2229⟩,⟨(R u51 Z3016 51),Z7104,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z1042,Z4816,(R Z7806 u116 116),Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5647,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2361 48),Z6450,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3225,Z7241,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3335,(R Z7281 u116 116),Z160⟩,⟨(R Z1116 u18 18),Z4871,(R Z7841 u116 116),(R Z1116 u18 18)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5708,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),Z6500,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3615,Z7581,(R Z347 u67 67)⟩,⟨(R u96 Z1244 96),(R Z5164 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1971,Z5833,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z6646,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z605,Z3861,Z7656,Z605⟩,⟨(R u32 Z1431 32),Z5375,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2131 u73 73),Z6060,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z2891 u116 116),Z6985,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z766,Z4628,(R Z7748 u116 116),Z766⟩,⟨Z1572,Z5528,Z1572,Z1572⟩,⟨(R u112 Z2275 112),Z6306,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7141,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3393,Z7434,(R u65 Z227 65)⟩,⟨(R u82 Z1140 82),(R Z4951 u127 127),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z1865 u116 116),Z5744,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2469 48),Z6536,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z380,Z3654,(R Z7599 u116 116),Z380⟩,⟨(R (R Z1306 u73 73) u81 81),Z5217,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2004,(R Z5862 u127 127),Z2004,Z2004⟩,⟨(R (R Z2755 u50 50) u53 53),Z6696,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z652,Z3881,Z7688,Z652⟩,⟨Z1483,(R Z5417 u127 127),Z1483,Z1483⟩,⟨Z2170,Z6098,Z2170,Z2170⟩,⟨Z2962,(R Z7010 u116 116),Z2962,Z2962⟩⟩,⟨⟨(R u82 Z927 82),Z4746,Z7772,(R u82 Z927 82)⟩,⟨(R u96 Z1606 96),Z5561,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2318,Z6338,Z2318,Z2318⟩,⟨(R Z3153 u127 127),Z7189,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨Z277,Z3458,(R Z7455 u116 116),Z277⟩,⟨Z1186,(R Z5055 u127 127),Z1186,Z1186⟩,⟨Z1907,Z5768,Z1907,Z1907⟩,⟨(R u112 Z2487 112),Z6576,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3704,Z7617,(R u9 (R u1 Z426 1) 9)⟩,⟨Z1349,Z5272,Z1349,Z1349⟩,⟨Z2027,Z5942,Z2027,Z2027⟩,⟨Z2783,Z6835,Z2783,Z2783⟩⟩,⟨⟨Z680,Z4156,Z7705,Z680⟩,⟨Z1508,Z5474,Z1508,Z1508⟩,⟨Z2189,(R Z6146 u116 116),Z2189,Z2189⟩,⟨Z2993,Z7051,Z2993,Z2993⟩⟩,⟨⟨Z999,Z4779,Z7789,Z999⟩,⟨(R u96 Z1650 96),Z5584,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,Z6424,Z2341,Z2341⟩,⟨Z3184,Z7223,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z310,Z3525,(R Z7477 u116 116),Z310⟩,⟨(R u32 Z1206 32),Z5106,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1950,(R Z5795 u127 127),Z1950,Z1950⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6612,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R u75 Z545 75),Z3816,Z7636,(R u75 Z545 75)⟩,⟨(R u75 Z1398 75),(R Z5309 u127 127),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2065 112),Z6012,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2834 u115 115) u127 127),Z6910,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩⟩,⟨⟨Z720,Z4484,(R Z7722 u116 116),Z720⟩,⟨(R u32 Z1531 32),Z5501,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2233 75),Z6200,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3035,Z7118,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4822,(R Z7818 u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5652 u127 127),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6458,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3235,Z7245,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3351,Z7414,(R (R Z165 u2 2) u3 3)⟩,⟨(R u82 Z1122 82),Z4879,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u112 Z2428 112),Z6508,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3619,Z7585,(R Z352 u67 67)⟩,⟨Z1255,Z5183,Z1255,Z1255⟩,⟨Z1975,(R Z5837 u127 127),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6658 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z621,Z3868,(R Z7661 u116 116),Z621⟩,⟨(R u96 Z1445 96),(R Z5389 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6989,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z777,Z4656,Z7753,Z777⟩,⟨(R u32 Z1576 32),Z5537,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z6314,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,(R Z7152 u116 116),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3399,(R Z7438 u116 116),(R u65 Z237 65)⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨(R Z1869 u116 116),Z5748,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2474 112),(R Z6546 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z392,Z3661,Z7603,Z392⟩,⟨(R Z1328 u18 18),Z5230,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2014,Z5866,Z2014,Z2014⟩,⟨Z2764,Z6712,Z2764,Z2764⟩⟩,⟨⟨Z659,Z3885,Z7692,Z659⟩,⟨Z1489,Z5429,Z1489,Z1489⟩,⟨Z2177,Z6110,Z2177,Z2177⟩,⟨(R (R Z2971 u50 50) u57 57),Z7020,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4754,(R Z7776 u116 116),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u32 Z1629 32),Z5568,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2328,Z6346,Z2328,Z2328⟩,⟨(R Z3157 u127 127),Z7193,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩⟩,⟨⟨⟨Z287,Z3464,Z7461,Z287⟩,⟨Z1190,Z5062,Z1190,Z1190⟩,⟨Z1918,(R Z5778 u127 127),Z1918,Z1918⟩,⟨(R u113 Z2515 113),(R Z6580 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z471,Z3733,(R Z7621 u116 116),Z471⟩,⟨Z1356,Z5283,Z1356,Z1356⟩,⟨(R u48 Z2032 48),Z5964,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2787,Z6848,Z2787,Z2787⟩⟩,⟨⟨Z697,Z4216,Z7709,Z697⟩,⟨Z1512,Z5478,Z1512,Z1512⟩,⟨Z2217,Z6154,Z2217,Z2217⟩,⟨Z2997,Z7096,Z2997,Z2997⟩⟩,⟨⟨(R u82 Z1016 82),Z4802,(R Z7797 u116 116),(R u82 Z1016 82)⟩,⟨(R u96 Z1654 96),(R Z5597 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2345,Z6432,Z2345,Z2345⟩,⟨Z3202,Z7228,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3533,Z7567,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),(R Z5114 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6620,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3827,Z7641,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u75 Z1402 75),Z5332,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2073 112),Z6022,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2839 u115 115) u127 127),Z6961,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨Z738,Z4528,Z7728,Z738⟩,⟨(R u32 Z1535 32),(R Z5505 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,(R Z6212 u116 116),Z2242,Z2242⟩,⟨(R Z3049 u115 115),(R Z7122 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z1076,(R Z4848 u127 127),(R Z7822 u116 116),Z1076⟩,⟨Z1750,(R Z5671 u127 127),Z1750,Z1750⟩,⟨(R u112 Z2385 112),Z6466,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7255,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3372,Z7418,Z187⟩,⟨(R u82 Z1127 82),(R Z4897 u127 127),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1840,Z5723,Z1840,Z1840⟩,⟨(R u112 Z2434 112),Z6516,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z357,Z3635,Z7589,Z357⟩,⟨Z1281,Z5187,Z1281,Z1281⟩,⟨Z1988,Z5848,Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z6668 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z628,Z3873,(R Z7674 u116 116),Z628⟩,⟨(R u96 Z1452 96),(R Z5402 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,(R Z6078 u116 116),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z6995 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4704,(R Z7757 u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),(R Z5541 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2307,Z6322,Z2307,Z2307⟩,⟨(R (R Z3130 u53 53) u57 57),Z7156,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z247,Z3436,Z7442,Z247⟩,⟨Z1167,(R Z5020 u127 127),Z1167,Z1167⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5752 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z6556,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z403,Z3668,Z7608,Z403⟩,⟨Z1336,Z5253,Z1336,Z1336⟩,⟨Z2019,(R Z5870 u127 127),Z2019,Z2019⟩,⟨Z2771,(R Z6787 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R Z667 u73 73),Z4016,Z7697,(R Z667 u73 73)⟩,⟨Z1500,Z5455,Z1500,Z1500⟩,⟨Z2181,Z6124,Z2181,Z2181⟩,⟨Z2984,(R Z7026 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4763,Z7780,(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1642 32),Z5574,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3166,Z7200,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3510,Z7469,(R Z294 u66 66)⟩,⟨Z1194,(R Z5087 u127 127),Z1194,Z1194⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨(R u113 Z2553 113),Z6588,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z498,Z3758,Z7625,Z498⟩,⟨Z1382,Z5293,Z1382,Z1382⟩,⟨(R u48 Z2044 48),Z5986,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2795,Z6856,Z2795,Z2795⟩⟩,⟨⟨Z705,Z4236,Z7714,Z705⟩,⟨Z1516,Z5484,Z1516,Z1516⟩,⟨(R u75 Z2224 75),Z6164,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3005,Z7100,Z3005,Z3005⟩⟩,⟨⟨Z1023,Z4806,Z7802,Z1023⟩,⟨(R u96 Z1658 96),(R Z5616 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z6442,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3210,Z7236,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z330,Z3564,(R Z7572 u116 116),Z330⟩,⟨(R u32 Z1221 32),Z5146,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,Z5811,Z1960,Z1960⟩,⟨(R u51 Z2633 51),Z6628,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z581,Z3831,(R Z7646 u116 116),Z581⟩,⟨(R u75 Z1406 75),(R Z5362 u127 127),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2864,Z6966,Z2864,Z2864⟩⟩,⟨⟨(R Z746 u11 11),Z4572,(R Z7735 u116 116),(R Z746 u11 11)⟩,⟨(R u96 Z1549 96),Z5514,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),Z6224,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3066,Z7126,Z3066,Z3066⟩⟩,⟨⟨(R Z1089 u81 81),Z4852,Z7832,(R Z1089 u81 81)⟩,⟨(R Z1762 u66 66),(R Z5697 u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2389 112),Z6480,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7261,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3328,Z7274,Z141⟩,⟨Z1095,Z4860,(R Z7837 u116 116),Z1095⟩,⟨Z1796,Z5705,Z1796,Z1796⟩,⟨(R u48 Z2404 48),Z6494,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z341,Z3596,Z7578,Z341⟩,⟨(R u96 Z1238 96),Z5160,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1968,(R Z5816 u127 127),Z1968,Z1968⟩,⟨Z2646,Z6640,Z2646,Z2646⟩⟩,⟨⟨(R u75 Z594 75),Z3854,Z7653,(R u75 Z594 75)⟩,⟨(R u32 Z1425 32),Z5371,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2112,Z6052,Z2112,Z2112⟩,⟨(R Z2887 u116 116),Z6982,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R u75 Z762 75),Z4604,Z7740,(R u75 Z762 75)⟩,⟨(R u96 Z1560 96),Z5522,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),Z6300,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,Z7133,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3382,Z7424,(R u65 Z221 65)⟩,⟨(R u82 Z1134 82),Z4916,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1848,(R Z5731 u127 127),Z1848,Z1848⟩,⟨(R u48 Z2461 48),Z6528,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z377,Z3644,Z7595,Z377⟩,⟨(R Z1302 u81 81),Z5211,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1996,(R Z5859 u127 127),Z1996,Z1996⟩,⟨Z2749,Z6684,Z2749,Z2749⟩⟩,⟨⟨Z646,Z3878,Z7681,Z646⟩,⟨Z1475,(R Z5414 u127 127),Z1475,Z1475⟩,⟨Z2166,Z6092,Z2166,Z2166⟩,⟨Z2946,Z7005,Z2946,Z2946⟩⟩,⟨⟨(R u82 Z920 82),(R Z4732 u127 127),Z7769,(R u82 Z920 82)⟩,⟨(R u96 Z1601 96),Z5555,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6332,Z2314,Z2314⟩,⟨Z3150,(R Z7162 u116 116),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3454,Z7452,(R (R Z270 u2 2) u5 5)⟩,⟨Z1180,Z5051,Z1180,Z1180⟩,⟨Z1901,(R Z5760 u127 127),Z1901,Z1901⟩,⟨(R u112 Z2483 112),Z6570,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3697,Z7614,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1343,(R Z5267 u127 127),Z1343,Z1343⟩,⟨Z2024,(R Z5930 u116 116),Z2024,Z2024⟩,⟨Z2780,Z6831,Z2780,Z2780⟩⟩,⟨⟨Z677,Z4104,Z7702,Z677⟩,⟨Z1505,(R Z5463 u127 127),Z1505,Z1505⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨Z2989,Z7046,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4774,(R Z7785 u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1647 96),Z5581,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,Z6418,Z2338,Z2338⟩,⟨Z3180,Z7220,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z300,Z3521,(R Z7474 u116 116),Z300⟩,⟨Z1199,Z5100,Z1199,Z1199⟩,⟨Z1934,Z5791,Z1934,Z1934⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6604,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3764,Z7633,(R (R Z509 u66 66) u73 73)⟩,⟨Z1395,(R Z5306 u127 127),Z1395,Z1395⟩,⟨(R u112 Z2058 112),(R Z6006 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z6888,Z2807,Z2807⟩⟩,⟨⟨Z716,Z4392,(R Z7719 u116 116),Z716⟩,⟨(R u32 Z1521 32),Z5497,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2230 75),Z6190,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u51 Z3017 51),Z7105,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z1044,Z4817,(R Z7807 u116 116),Z1044⟩,⟨Z1712,(R Z5649 u127 127),Z1712,Z1712⟩,⟨(R u48 Z2362 48),Z6452,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3226,(R Z7242 u116 116),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3337,Z7411,Z161⟩,⟨(R Z1117 u18 18),Z4874,(R Z7842 u116 116),(R Z1117 u18 18)⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u48 Z2409 48),Z6502,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3616,(R Z7582 u116 116),(R Z348 u67 67)⟩,⟨(R u96 Z1245 96),Z5167,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1972,(R Z5834 u127 127),Z1972,Z1972⟩,⟨(R u113 Z2712 113),Z6648,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z617,Z3862,Z7657,Z617⟩,⟨(R u32 Z1432 32),Z5378,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2133 u73 73),Z6062,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z2892 u116 116),(R Z6986 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u75 Z767 75),Z4632,Z7749,(R u75 Z767 75)⟩,⟨(R u32 Z1573 32),Z5529,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z6308,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3103 u116 116),Z7142,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3394,Z7435,(R u65 Z231 65)⟩,⟨Z1145,Z4957,Z1145,Z1145⟩,⟨Z1866,Z5745,Z1866,Z1866⟩,⟨(R u48 Z2471 48),Z6538,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z382,Z3656,Z7600,Z382⟩,⟨Z1307,Z5218,Z1307,Z1307⟩,⟨Z2006,Z5863,Z2006,Z2006⟩,⟨(R (R Z2757 u50 50) u53 53),Z6700,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z653,Z3882,Z7689,Z653⟩,⟨Z1484,Z5422,Z1484,Z1484⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,⟨Z2965,(R Z7016 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z4750 u127 127),Z7773,(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R Z1624 u127 127),Z5562,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2319,Z6340,Z2319,Z2319⟩,⟨(R Z3154 u127 127),Z7190,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩⟩,⟨⟨⟨Z281,Z3460,Z7457,Z281⟩,⟨Z1187,(R Z5056 u127 127),Z1187,Z1187⟩,⟨Z1911,Z5770,Z1911,Z1911⟩,⟨(R u113 Z2507 113),(R Z6577 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3708,(R Z7618 u116 116),Z459⟩,⟨(R u82 Z1350 82),Z5277,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2028,Z5950,Z2028,Z2028⟩,⟨Z2784,Z6836,Z2784,Z2784⟩⟩,⟨⟨Z692,Z4164,(R Z7706 u116 116),Z692⟩,⟨Z1509,Z5475,Z1509,Z1509⟩,⟨Z2200,(R Z6148 u116 116),Z2200,Z2200⟩,⟨Z2994,Z7069,Z2994,Z2994⟩⟩,⟨⟨(R Z1010 u18 18),(R Z4798 u127 127),Z7792,(R Z1010 u18 18)⟩,⟨(R u96 Z1651 96),(R Z5585 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,(R Z6426 u116 116),Z2342,Z2342⟩,⟨Z3189,Z7224,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z320,Z3527,(R Z7478 u116 116),Z320⟩,⟨(R u32 Z1209 32),Z5107,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6614,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R u75 Z548 75),Z3817,(R Z7637 u116 116),(R u75 Z548 75)⟩,⟨Z1399,Z5310,Z1399,Z1399⟩,⟨(R u112 Z2067 112),Z6014,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z6940 u116 116),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩⟩,⟨⟨Z721,Z4488,Z7723,Z721⟩,⟨(R u32 Z1532 32),(R Z5502 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2234 75),Z6204,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3041,Z7119,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z4825 u127 127),(R Z7819 u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5658,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6460,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3236,Z7246,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3352,Z7415,Z184⟩,⟨Z1124,Z4884,Z1124,Z1124⟩,⟨Z1828,(R Z5716 u127 127),Z1828,Z1828⟩,⟨(R u112 Z2429 112),(R Z6510 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z353,Z3620,Z7586,Z353⟩,⟨(R u9 Z1260 9),Z5184,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6660 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z622,Z3869,Z7665,Z622⟩,⟨(R u96 Z1446 96),Z5399,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,Z6072,Z2144,Z2144⟩,⟨(R u113 Z2928 113),Z6990,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4664,(R Z7754 u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5538,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z6316,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7153,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3432,Z7439,(R u65 Z238 65)⟩,⟨Z1161,Z5010,Z1161,Z1161⟩,⟨(R Z1870 u116 116),(R Z5749 u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2475 112),(R Z6548 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z398,Z3663,Z7604,Z398⟩,⟨(R Z1329 u18 18),Z5231,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2015,(R Z5867 u127 127),Z2015,Z2015⟩,⟨Z2768,Z6753,Z2768,Z2768⟩⟩,⟨⟨Z660,Z3886,Z7693,Z660⟩,⟨Z1497,(R Z5430 u127 127),Z1497,Z1497⟩,⟨Z2178,Z6112,Z2178,Z2178⟩,⟨Z2978,(R Z7023 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4757,Z7777,(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u32 Z1633 32),Z5569,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2329,Z6348,Z2329,Z2329⟩,⟨Z3158,Z7195,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z288,Z3465,(R Z7462 u116 116),Z288⟩,⟨Z1191,Z5065,Z1191,Z1191⟩,⟨Z1920,Z5780,Z1920,Z1920⟩,⟨(R u113 Z2516 113),Z6582,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z472,Z3735,(R Z7622 u116 116),Z472⟩,⟨Z1360,(R Z5284 u127 127),Z1360,Z1360⟩,⟨(R u48 Z2038 48),Z5970,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z2792 51),Z6849,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z702,Z4220,Z7710,Z702⟩,⟨Z1513,Z5479,Z1513,Z1513⟩,⟨Z2218,Z6156,Z2218,Z2218⟩,⟨Z2998,Z7097,Z2998,Z2998⟩⟩,⟨⟨(R u82 Z1017 82),Z4803,Z7798,(R u82 Z1017 82)⟩,⟨(R u96 Z1655 96),Z5603,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2346,Z6434,Z2346,Z2346⟩,⟨Z3206,Z7229,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3536,Z7568,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),(R Z5137 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1956,Z5808,Z1956,Z1956⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6622,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3828,Z7642,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u75 Z1403 75),Z5335,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2074 112),Z6024,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z6962,Z2840,Z2840⟩⟩,⟨⟨Z739,Z4536,Z7731,Z739⟩,⟨(R u96 Z1546 96),Z5506,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),Z6216,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7123,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z1077,Z4849,Z7823,Z1077⟩,⟨Z1759,(R Z5679 u127 127),Z1759,Z1759⟩,⟨(R u112 Z2386 112),Z6468,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7257,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3373,Z7419,(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1128 82),Z4898,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1843,(R Z5724 u127 127),Z1843,Z1843⟩,⟨(R u112 Z2436 112),Z6518,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z359,Z3637,Z7590,Z359⟩,⟨Z1284,(R Z5189 u127 127),Z1284,Z1284⟩,⟨Z1989,(R Z5849 u127 127),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z6672 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u9 Z630 9),Z3874,(R Z7675 u116 116),(R u9 Z630 9)⟩,⟨(R u96 Z1456 96),Z5410,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2158,(R Z6080 u116 116),Z2158,Z2158⟩,⟨(R u113 Z2936 113),Z7001,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4708 u127 127),(R Z7758 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5543,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z6324,Z2310,Z2310⟩,⟨(R (R Z3131 u53 53) u57 57),Z7157,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z261,Z3437,Z7443,Z261⟩,⟨Z1173,(R Z5028 u127 127),Z1173,Z1173⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5753,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6560,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z404,Z3670,Z7610,Z404⟩,⟨(R u82 Z1338 82),(R Z5257 u127 127),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2020,(R Z5871 u127 127),Z2020,Z2020⟩,⟨Z2773,Z6807,Z2773,Z2773⟩⟩,⟨⟨(R Z669 u73 73),Z4020,Z7698,(R Z669 u73 73)⟩,⟨Z1501,Z5456,Z1501,Z1501⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨Z2985,Z7032,Z2985,Z2985⟩⟩,⟨⟨Z967,Z4764,Z7781,Z967⟩,⟨(R u96 Z1643 96),(R Z5576 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,Z6408,Z2333,Z2333⟩,⟨Z3167,Z7215,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3512,Z7470,(R Z295 u66 66)⟩,⟨Z1195,Z5091,Z1195,Z1195⟩,⟨Z1929,(R Z5785 u127 127),Z1929,Z1929⟩,⟨(R u113 Z2554 113),Z6592,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,Z3759,Z7626,Z501⟩,⟨(R Z1385 u11 11),Z5298,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2045 48),Z5990,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2796,(R Z6863 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z706,Z4248,Z7715,Z706⟩,⟨Z1517,Z5486,Z1517,Z1517⟩,⟨(R u75 Z2225 75),Z6168,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3006,(R Z7101 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u82 Z1027 82),Z4808,(R Z7803 u116 116),(R u82 Z1027 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5621,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2352 48),Z6444,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,Z7238,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z334,Z3566,Z7573,Z334⟩,⟨(R u96 Z1229 96),(R Z5147 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1962,Z5812,Z1962,Z1962⟩,⟨(R u51 Z2634 51),(R Z6630 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R Z588 u11 11),Z3832,Z7648,(R Z588 u11 11)⟩,⟨Z1408,Z5363,Z1408,Z1408⟩,⟨Z2084,Z6036,Z2084,Z2084⟩,⟨Z2865,Z6969,Z2865,Z2865⟩⟩,⟨⟨(R Z747 u11 11),Z4576,Z7736,(R Z747 u11 11)⟩,⟨(R u96 Z1556 96),Z5518,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),Z6226,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3067,Z7127,Z3067,Z3067⟩⟩,⟨⟨(R Z1090 u81 81),Z4854,(R Z7833 u116 116),(R Z1090 u81 81)⟩,⟨(R Z1763 u66 66),Z5700,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2390 112),Z6484,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7263,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3331,Z7276,Z158⟩,⟨Z1099,(R Z4867 u127 127),(R Z7838 u116 116),Z1099⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5706 u127 127),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6496,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z342,Z3613,Z7579,Z342⟩,⟨(R u96 Z1241 96),Z5161,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1969,Z5830,Z1969,Z1969⟩,⟨Z2647,Z6642,Z2647,Z2647⟩⟩,⟨⟨(R u75 Z595 75),Z3859,(R Z7654 u116 116),(R u75 Z595 75)⟩,⟨(R u32 Z1426 32),(R Z5372 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2115,Z6056,Z2115,Z2115⟩,⟨(R Z2888 u116 116),Z6983,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R u75 Z763 75),(R Z4620 u127 127),Z7741,(R u75 Z763 75)⟩,⟨(R u96 Z1561 96),Z5524,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),Z6302,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,Z7138,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3384,Z7427,(R u65 Z225 65)⟩,⟨(R u82 Z1138 82),(R Z4920 u127 127),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1851,Z5733,Z1851,Z1851⟩,⟨(R u48 Z2462 48),Z6532,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z378,Z3652,Z7597,Z378⟩,⟨(R (R Z1304 u73 73) u81 81),Z5213,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1997,Z5860,Z1997,Z1997⟩,⟨Z2750,Z6688,Z2750,Z2750⟩⟩,⟨⟨Z647,Z3879,Z7685,Z647⟩,⟨Z1477,Z5415,Z1477,Z1477⟩,⟨Z2167,Z6094,Z2167,Z2167⟩,⟨Z2958,Z7007,Z2958,Z2958⟩⟩,⟨⟨(R u82 Z922 82),Z4736,(R Z7770 u116 116),(R u82 Z922 82)⟩,⟨(R u96 Z1603 96),(R Z5558 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,Z6334,Z2315,Z2315⟩,⟨Z3151,Z7168,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3455,Z7453,(R (R Z272 u2 2) u5 5)⟩,⟨Z1181,(R Z5053 u127 127),Z1181,Z1181⟩,⟨Z1905,Z5764,Z1905,Z1905⟩,⟨(R u112 Z2484 112),Z6572,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3701,Z7615,(R u9 (R u1 Z423 1) 9)⟩,⟨(R u82 Z1347 82),Z5268,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2025,Z5934,Z2025,Z2025⟩,⟨Z2781,Z6832,Z2781,Z2781⟩⟩,⟨⟨Z678,Z4124,Z7703,Z678⟩,⟨Z1506,Z5464,Z1506,Z1506⟩,⟨Z2187,Z6140,Z2187,Z2187⟩,⟨Z2991,Z7049,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4775,(R Z7786 u116 116),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5582,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,Z6420,Z2339,Z2339⟩,⟨Z3181,(R Z7221 u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z308,Z3522,(R Z7475 u116 116),Z308⟩,⟨Z1200,(R Z5101 u127 127),Z1200,Z1200⟩,⟨Z1943,Z5792,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z6608 u116 116),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3810,Z7634,(R (R Z510 u66 66) u73 73)⟩,⟨(R u75 Z1396 75),Z5307,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2061 112),(R Z6008 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,Z6904,Z2823,Z2823⟩⟩,⟨⟨Z718,Z4396,(R Z7720 u116 116),Z718⟩,⟨(R u32 Z1522 32),(R Z5498 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2231 75),Z6196,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3018,Z7106,Z3018,Z3018⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4818,Z7810,(R (R Z1064 u17 17) u53 53)⟩,⟨Z1723,Z5650,Z1723,Z1723⟩,⟨(R u48 Z2363 48),Z6454,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3233,Z7243,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3339,Z7412,(R (R Z163 u2 2) u3 3)⟩,⟨Z1119,(R Z4875 u127 127),Z7846,Z1119⟩,⟨Z1819,Z5713,Z1819,Z1819⟩,⟨(R u48 Z2410 48),Z6504,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3617,Z7583,(R Z349 u67 67)⟩,⟨(R u96 Z1247 96),(R Z5171 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1973,Z5835,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6652,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,Z3863,Z7658,Z618⟩,⟨(R u96 Z1440 96),(R Z5381 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2134 u73 73),Z6064,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2921 113),Z6987,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z769 75),Z4640,Z7751,(R u75 Z769 75)⟩,⟨(R u32 Z1574 32),(R Z5531 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z6310,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3104 u116 116),Z7143,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3395,Z7436,(R u65 Z232 65)⟩,⟨Z1148,Z4971,Z1148,Z1148⟩,⟨(R Z1867 u116 116),(R Z5746 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2472 112),Z6540,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z383,Z3658,Z7601,Z383⟩,⟨Z1314,(R Z5221 u127 127),Z1314,Z1314⟩,⟨Z2009,Z5864,Z2009,Z2009⟩,⟨(R (R Z2759 u50 50) u53 53),Z6704,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z654,Z3883,Z7690,Z654⟩,⟨Z1485,Z5423,Z1485,Z1485⟩,⟨Z2172,Z6102,Z2172,Z2172⟩,⟨(R (R Z2967 u50 50) u57 57),Z7017,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4751,Z7774,(R u82 (R Z931 u81 81) 82)⟩,⟨(R u32 Z1627 32),Z5563,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z6342,Z2326,Z2326⟩,⟨(R Z3155 u127 127),Z7191,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩⟩,⟨⟨⟨Z282,Z3462,Z7459,Z282⟩,⟨Z1188,Z5058,Z1188,Z1188⟩,⟨Z1912,Z5771,Z1912,Z1912⟩,⟨(R u113 Z2508 113),(R Z6578 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u9 Z460 9),Z3710,(R Z7619 u116 116),(R u9 Z460 9)⟩,⟨(R u82 Z1351 82),Z5280,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2029,Z5956,Z2029,Z2029⟩,⟨Z2785,Z6837,Z2785,Z2785⟩⟩,⟨⟨Z694,Z4172,Z7707,Z694⟩,⟨Z1510,Z5476,Z1510,Z1510⟩,⟨Z2201,Z6150,Z2201,Z2201⟩,⟨Z2995,Z7075,Z2995,Z2995⟩⟩,⟨⟨Z1014,Z4799,Z7794,Z1014⟩,⟨(R u96 Z1652 96),(R Z5586 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2343,(R Z6428 u116 116),Z2343,Z2343⟩,⟨Z3192,Z7225,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3528,Z7481,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z5110,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1953,(R Z5801 u127 127),Z1953,Z1953⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6616,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R u75 Z557 75),Z3823,Z7639,(R u75 Z557 75)⟩,⟨(R u75 Z1400 75),(R Z5311 u127 127),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2070 112),Z6016,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2836 u115 115),Z6959,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z723,(R Z4512 u127 127),Z7725,Z723⟩,⟨(R u32 Z1533 32),Z5503,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2235 75),Z6206,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3046 u115 115) u127 127),Z7120,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z1070,Z4827,(R Z7820 u116 116),Z1070⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5661,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6462,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3264,Z7250,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3353,Z7416,Z185⟩,⟨Z1125,Z4894,Z1125,Z1125⟩,⟨Z1834,Z5720,Z1834,Z1834⟩,⟨(R u112 Z2431 112),(R Z6512 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z354,Z3632,Z7587,Z354⟩,⟨(R u9 Z1266 9),Z5185,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z1977,(R Z5846 u127 127),Z1977,Z1977⟩,⟨(R u113 Z2720 113),(R Z6664 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u9 Z624 9),Z3870,(R Z7667 u116 116),(R u9 Z624 9)⟩,⟨(R u96 Z1450 96),Z5400,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,Z6074,Z2145,Z2145⟩,⟨(R u113 Z2930 113),Z6992,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4672 u127 127),(R Z7755 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5539,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6318,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7154,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3433,Z7440,(R u65 Z239 65)⟩,⟨Z1163,(R Z5011 u127 127),Z1163,Z1163⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z6552,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z400,Z3665,Z7605,Z400⟩,⟨(R Z1333 u18 18),Z5238,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2016,(R Z5868 u127 127),Z2016,Z2016⟩,⟨Z2769,Z6757,Z2769,Z2769⟩⟩,⟨⟨(R Z665 u73 73),Z3996,Z7695,(R Z665 u73 73)⟩,⟨Z1498,Z5434,Z1498,Z1498⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨Z2979,(R Z7024 u116 116),Z2979,Z2979⟩⟩,⟨⟨Z936,Z4758,Z7778,Z936⟩,⟨(R u32 Z1634 32),Z5570,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨Z3163,(R Z7196 u116 116),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z289,Z3467,Z7466,Z289⟩,⟨Z1192,Z5068,Z1192,Z1192⟩,⟨Z1922,Z5781,Z1922,Z1922⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z478,Z3741,Z7623,Z478⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨(R u48 Z2039 48),Z5972,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z2793 51),(R Z6850 u116 116),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z703,Z4224,(R Z7712 u116 116),Z703⟩,⟨Z1514,(R Z5480 u127 127),Z1514,Z1514⟩,⟨(R u75 Z2219 75),Z6160,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2999,Z7098,Z2999,Z2999⟩⟩,⟨⟨(R u82 Z1018 82),Z4804,Z7799,(R u82 Z1018 82)⟩,⟨(R u96 Z1656 96),Z5608,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2347,Z6436,Z2347,Z2347⟩,⟨Z3207,Z7231,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z328,Z3543,Z7569,Z328⟩,⟨(R u32 Z1218 32),Z5139,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6624,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3829,Z7643,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1404,Z5338,Z1404,Z1404⟩,⟨(R u112 Z2076 112),Z6028,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,Z6964,Z2841,Z2841⟩⟩,⟨⟨Z740,Z4560,Z7732,Z740⟩,⟨(R u96 Z1547 96),(R Z5507 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z6218,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3051 u115 115) u127 127),Z7124,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z1078,Z4850,Z7825,Z1078⟩,⟨(R Z1760 u66 66),(R Z5686 u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2387 112),(R Z6472 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7258,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3375,Z7421,(R (R Z189 u66 66) u67 67)⟩,⟨Z1129,(R Z4900 u127 127),Z1129,Z1129⟩,⟨Z1844,Z5727,Z1844,Z1844⟩,⟨(R u48 Z2456 48),Z6520,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z360,Z3639,(R Z7591 u116 116),Z360⟩,⟨Z1287,(R Z5191 u127 127),Z1287,Z1287⟩,⟨Z1990,Z5850,Z1990,Z1990⟩,⟨Z2731,Z6674,Z2731,Z2731⟩⟩,⟨⟨(R u9 Z631 9),Z3875,(R Z7676 u116 116),(R u9 Z631 9)⟩,⟨(R u96 Z1457 96),(R Z5411 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2159,Z6084,Z2159,Z2159⟩,⟨(R u113 Z2937 113),Z7002,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4712,Z7761,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1582 32),Z5547,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,(R Z6326 u116 116),Z2311,Z2311⟩,⟨Z3137,(R Z7159 u116 116),Z3137,Z3137⟩⟩⟩,⟨⟨⟨Z262,Z3439,Z7446,Z262⟩,⟨Z1175,(R Z5041 u127 127),Z1175,Z1175⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5757,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6562,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z405,Z3672,Z7611,Z405⟩,⟨Z1340,Z5263,Z1340,Z1340⟩,⟨Z2021,(R Z5872 u127 127),Z2021,Z2021⟩,⟨Z2774,Z6811,Z2774,Z2774⟩⟩,⟨⟨(R Z670 u73 73),Z4032,(R Z7699 u116 116),(R Z670 u73 73)⟩,⟨Z1502,Z5459,Z1502,Z1502⟩,⟨Z2183,Z6130,Z2183,Z2183⟩,⟨Z2986,Z7040,Z2986,Z2986⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z4767 u127 127),(R Z7782 u116 116),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z5577,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z6412,Z2334,Z2334⟩,⟨Z3175,Z7216,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3515,Z7471,(R Z296 u66 66)⟩,⟨Z1196,Z5092,Z1196,Z1196⟩,⟨Z1930,Z5786,Z1930,Z1930⟩,⟨(R u113 (R u82 Z2555 82) 113),Z6594,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z504,Z3760,Z7628,Z504⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨(R u48 Z2047 48),Z5992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2797,Z6867,Z2797,Z2797⟩⟩,⟨⟨Z707,Z4288,Z7716,Z707⟩,⟨Z1518,(R Z5487 u127 127),Z1518,Z1518⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u51 Z3008 51),Z7102,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u82 Z1029 82),Z4811,(R Z7804 u116 116),(R u82 Z1029 82)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5624 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2359 48),Z6446,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3223,Z7239,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z335,Z3572,Z7574,Z335⟩,⟨(R u96 Z1232 96),Z5152,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1963,(R Z5813 u127 127),Z1963,Z1963⟩,⟨(R u51 Z2636 51),(R Z6632 u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R Z590 u11 11),Z3842,Z7650,(R Z590 u11 11)⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2090 9),Z6042,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2866,Z6971,Z2866,Z2866⟩⟩,⟨⟨Z748,(R Z4588 u127 127),Z7737,Z748⟩,⟨(R u96 Z1557 96),Z5519,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),Z6228,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3073,Z7128,Z3073,Z3073⟩⟩,⟨⟨(R Z1091 u81 81),Z4857,(R Z7834 u116 116),(R Z1091 u81 81)⟩,⟨Z1765,(R Z5701 u127 127),Z1765,Z1765⟩,⟨Z2399,Z6486,Z2399,Z2399⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40233 ok40233)
