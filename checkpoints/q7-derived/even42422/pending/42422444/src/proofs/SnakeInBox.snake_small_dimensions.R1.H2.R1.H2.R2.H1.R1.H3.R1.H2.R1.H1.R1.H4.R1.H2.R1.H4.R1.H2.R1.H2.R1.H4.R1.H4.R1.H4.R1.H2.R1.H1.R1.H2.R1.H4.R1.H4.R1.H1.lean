import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34078 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3326229) (lf 1171593) (lf 1171593)) (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509478091) (lf 84671925010446) (lf 129206509478091) (lf 129206509478091)) (node (lf 778329) (lf 134153975529546) (lf 778329) (lf 778329))) (node (node (lf 113811198713999) (lf 3260741) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740197) (lf 8043699252721969889338) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 9224470993237368012814) (lf 5436465229) (lf 5436465229)) (lf 1639378441399271468)) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 13556596769) (lf 1531963) (lf 1531963)) (node (lf 65426915254355) (lf 115458787917846) (lf 65426915254355) (lf 65426915254355)) (lf 136905641074869)) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056817) (lf 78074720927756) (lf 1056817) (lf 1056817)) (node (lf 121510733439179) (lf 135250937036836) (lf 121510733439179) (lf 121510733439179)) (lf 68727732084845))) (node (node (node (lf 1188972293469110281) (lf 3490077) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8707709976289488437388) (lf 7600842279266732589100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9224110705267177717774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2105561) (lf 8707755013380910923826) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849055752) (lf 3490125) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002857885867424759972) (lf 725160913262510092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 7748380189865518874644) (lf 16174948553) (lf 16174948553)) (lf 16175161551)) (node (node (lf 7969822190145161560200) (lf 3408255) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004373065261234) (lf 76974940848136) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976631495) (lf 9076707893861119770646) (lf 122609976631495) (lf 122609976631495)) (lf 140204444672243)) (node (node (lf 270367) (lf 6715398554930970476572) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 7231817308207136849932) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029675210) (lf 97867675353126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104664395965))) (node (node (node (lf 614413) (lf 3424553) (lf 614413) (lf 614413)) (node (lf 7583703057) (lf 7896107278036934131756) (lf 7583703057) (lf 7583703057)) (node (lf 121509793800333) (lf 129751902421006) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547845) (lf 9002920943954426413126) (lf 16443547845) (lf 16443547845))) (node (node (lf 1243039678521868309) (lf 3539287) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135802102669479) (lf 891801246435426318) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 7453367392674450538516) (lf 1744981) (lf 1744981)) (lf 1657395039200477232)) (node (node (lf 120409073901723) (lf 7379472327789397770256) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 84671522357256) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 107762474844186) (lf 8120901719) (lf 8120901719)) (lf 13872528070710259286072)) (node (node (lf 125355869667493) (lf 9298077833243826683932) (lf 125355869667493) (lf 125355869667493)) (node (lf 5839069255) (lf 7305712370893166362636) (lf 5839069255) (lf 5839069255)) (node (lf 14832853197) (lf 7453376409769309945894) (lf 14832853197) (lf 14832853197)) (lf 17114587327))) (node (node (node (lf 112161730035853) (lf 3359031) (lf 112161730035853) (lf 112161730035853)) (node (lf 102816619602099) (lf 9298113871936450363438) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448523) (lf 7453376396575170412558) (lf 14027448523) (lf 14027448523)) (lf 136355549839560)) (node (node (lf 1252030385236410391) (lf 3408241) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 891797397272313882) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 6125057705276382412822) (lf 134704470319253) (lf 134704470319253)) (lf 9224480056519836713138)) (node (node (lf 86322065875085) (lf 7822131139562495524888) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 134149546344456) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 9224263834251578359834) (lf 14564270233) (lf 14564270233)) (lf 1702429936633724986)) (node (node (lf 31338833158153) (lf 7822230222052832739358) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 9076464695083194810382) (lf 13490512069) (lf 13490512069)) (node (lf 6376054815) (lf 137450899849266) (lf 6376054815) (lf 6376054815)) (lf 3383707)))) (node (node (node (node (lf 1237135) (lf 3293463) (lf 1237135) (lf 1237135)) (node (lf 97318390243469) (lf 8043744273325080887326) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 8707556835206096961550) (lf 119860593524939) (lf 119860593524939)) (node (lf 761937) (lf 134154512400466) (lf 761937) (lf 761937))) (node (node (lf 113811198828687) (lf 3260743) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995733) (lf 8855419042361449857082) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436448841) (lf 84672327663636) (lf 5436448841) (lf 5436448841)) (lf 139104396091621)) (node (node (lf 84626873552489231146975240) (lf 3244411) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624193450011) (lf 14094180434) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003799) (lf 137449020801046) (lf 65426781003799) (lf 65426781003799)) (lf 9298276040563618513108)) (node (node (lf 86441664369572614550765582) (lf 7379409283991684235292) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 5682263784414951669772) (lf 1564849) (lf 1564849)) (node (lf 121510733373595) (lf 7453367401470543560740) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366109))) (node (node (node (lf 10268844169) (lf 3440927) (lf 10268844169) (lf 10268844169)) (node (lf 11879702695) (lf 7527082324569524437036) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323595) (lf 7305658328797149446158) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445732885817342951584) (lf 8707773027779420438578) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114908697043081) (lf 3539279) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 882794047046451212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 108861583835156) (lf 1728595) (lf 1728595)) (lf 16174932143)) (node (node (lf 50029859676187) (lf 3539327) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 78074452492296) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 90170288537626) (lf 118211661586583) (lf 118211661586583)) (lf 140204444672183)) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 6567788564747913576460) (lf 178126521434181) (lf 178126521434181)) (node (lf 9224362949183415074970) (lf 115459861659686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445872513899808129212))) (node (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9298059827641410191404) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 7231925395697705566222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974887) (lf 9076897071433748742214) (lf 974887) (lf 974887))) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 693635715132768276) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 8707754996888236507156) (lf 64327135043605) (lf 64327135043605)) (lf 1974449)) (node (node (lf 119859250954395) (lf 9150359758868735950864) (lf 119859250954395) (lf 119859250954395)) (node (lf 12684992669) (lf 9076491713382424199176) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 129752707727386) (lf 5973385241) (lf 5973385241)) (lf 16712130777)) (node (node (lf 30239724216359) (lf 9150566931048665137180) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893181639) (lf 9076689873965052117004) (lf 13893181639) (lf 13893181639)) (node (lf 16980353237) (lf 9224281855247157641254) (lf 16980353237) (lf 16980353237)) (lf 1056889))) (node (node (node (lf 5301739535) (lf 3522875) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620331187) (lf 7822320306140008218676) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448463) (lf 9076689875064563744782) (lf 14027448463) (lf 14027448463)) (lf 136355549610152)) (node (node (lf 10671562903) (lf 3539313) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 11141128230) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 7453223278585886048278) (lf 134705007206597) (lf 134705007206597)) (lf 68727329169461)) (node (node (lf 121506572230797) (lf 7822194189957278826520) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 9002893888271801679880) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978131) (lf 9076897047244492931098) (lf 67626206978131) (lf 67626206978131)) (lf 139105067229403)) (node (node (lf 97318121824421) (lf 7379535385880762466334) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399365) (lf 6124994650483552600078) (lf 14027399365) (lf 14027399365)) (node (lf 14967070935) (lf 129755526299716) (lf 14967070935) (lf 14967070935)) (lf 3293449)))) (node (node (node (node (lf 1630359) (lf 3473689) (lf 1630359) (lf 1630359)) (node (lf 130304812884133) (lf 9298140884738121613342) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 90169483231246) (lf 1679437) (lf 1679437)) (node (lf 1827033) (lf 135255768875116) (lf 1827033) (lf 1827033))) (node (node (lf 26939175854093) (lf 3424585) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 9298122900026426048596) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965201) (lf 90169885884436) (lf 7583965201) (lf 7583965201)) (lf 139104127590605)) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399648923) (lf 17248993398) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215151174) (lf 7453367393773962166294) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9298262528114529304756)) (node (node (lf 105014032031887) (lf 7895918118056491204636) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548465) (lf 7748299120674179547148) (lf 1548465) (lf 1548465)) (node (lf 122610245066907) (lf 7453376408669798318116) (lf 122610245066907) (lf 122610245066907)) (lf 114852675792889672121417788))) (node (node (node (lf 13490135177) (lf 3178789) (lf 13490135177) (lf 13490135177)) (node (lf 855780697969049742) (lf 8043591158634331406380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713566560397) (lf 9002758783581515202574) (lf 112713566560397) (lf 112713566560397)) (node (lf 16242262244) (lf 9076861031641613434930) (lf 16242262244) (lf 16242262244))) (node (node (lf 7674638256168252850316) (lf 3277139) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 1107974028415385612) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 134150351650836) (lf 185823505580115) (lf 185823505580115)) (lf 139654084772046)) (node (node (lf 3959676955) (lf 7822104113566684741648) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 7453124191697502322696) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 91269800181786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310192311)) (node (node (lf 1351717) (lf 7896044218846057807900) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 107761535320076) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6241869901) (lf 137450094542886) (lf 6241869901) (lf 6241869901)) (lf 115457138711704186634616894))) (node (node (node (lf 24740957921293) (lf 3162419) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 9298086849239174463532) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 8707664921597154050062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175112361) (lf 9224471026222716846154) (lf 16175112361) (lf 16175112361))) (node (node (lf 116560313385109) (lf 3490145) (lf 116560313385109) (lf 116560313385109)) (node (lf 135801968320663) (lf 10066599958) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 9002920916466635718676) (lf 119311307530437) (lf 119311307530437)) (lf 16443662547)) (node (node (lf 33537051025429) (lf 8043618164838932889616) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 7231871349203642138632) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 7305712378589747757082) (lf 14564384981) (lf 14564384981)) (lf 2056315)) (node (node (lf 100617059377319) (lf 8043537107742221467678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 81373390077966) (lf 1646665) (lf 1646665)) (node (lf 16980353181) (lf 9224317884044176670758) (lf 16980353181) (lf 16980353181)) (lf 2105593))) (node (node (node (lf 5301854223) (lf 3440961) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 7822347327737772490804) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 9076707889463073259534) (lf 14966972619) (lf 14966972619)) (lf 2056427)) (node (node (lf 14429659287) (lf 3309941) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 11945787425) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 9224110709665224228886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028083)) (node (node (lf 8117288054694580748428) (lf 7896017195049270280216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325167) (lf 9002902895471056437256) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195803) (lf 9076545771971115532324) (lf 67626341195803) (lf 67626341195803)) (lf 140204578660539)) (node (node (lf 12416524455) (lf 7896044219945569435678) (lf 12416524455) (lf 12416524455)) (node (lf 13490495625) (lf 7305586271203111387150) (lf 13490495625) (lf 13490495625)) (node (lf 14967038159) (lf 111063962566726) (lf 14967038159) (lf 14967038159)) (lf 3440913)))) (node (node (node (node (lf 22541666230281) (lf 3375389) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 7379508369780556333096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162629) (lf 7748371179367729233934) (lf 59928820162629) (lf 59928820162629)) (node (lf 1810649) (lf 137455463252086) (lf 1810649) (lf 1810649))) (node (node (lf 82208726765350394861289480) (lf 3162443) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103915996881045) (lf 666607520298729480) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448465) (lf 9002749779680795328532) (lf 14027448465) (lf 14027448465)) (lf 9298240007368016167084)) (node (node (lf 6789122479188201341064) (lf 3506557) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610995) (lf 909835981346619425) (lf 138001528610995) (lf 138001528610995)) (node (lf 119311441748167) (lf 8707754997987748134934) (lf 119311441748167) (lf 119311441748167)) (lf 69827109511255)) (node (node (lf 8191210140627843104918) (lf 9297870667660967264284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 82472767504396) (lf 1515681) (lf 1515681)) (node (lf 138003407855819) (lf 9224263839749136498724) (lf 138003407855819) (lf 138003407855819)) (lf 139105067180221))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 9371756731943835041836) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323589) (lf 107761669537806) (lf 130306155323589) (lf 130306155323589)) (node (lf 1876133) (lf 9224263857341322543172) (lf 1876133) (lf 1876133))) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 9529729038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119861130461395) (lf 7305712375291212873748) (lf 119861130461395) (lf 119861130461395)) (lf 139653681889454)) (node (node (lf 10404369013426501156891) (lf 6862900443329807499280) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8389107741) (lf 9224011622776840503304) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 7748380193164053757978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1144050661371592886)) (node (node (lf 99517413531813) (lf 9297996768450533867548) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554316997) (lf 129751768203276) (lf 125358554316997) (lf 125358554316997)) (node (lf 6241820701) (lf 7748515307749944885286) (lf 6241820701) (lf 6241820701)) (lf 17114816735))) (node (node (node (lf 112711552966797) (lf 3326259) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 7379508373079091216430) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623686) (lf 7453367389375915655182) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 16712081609)) (node (node (lf 30238650343447) (lf 3244397) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1125988427595989014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 7231817313704694988822) (lf 134705007206611) (lf 134705007206611)) (lf 16577880243)) (node (node (lf 85835946946058649289785356) (lf 8043483061248158040088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 108860778528776) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 8707745992987516633114) (lf 14564368585) (lf 14564368585)) (lf 69827243499579)) (node (node (lf 100067236446375) (lf 7600833264370896437278) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039095304) (lf 7453151216593801478158) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8523604059) (lf 115460666966066) (lf 8523604059) (lf 8523604059)) (lf 3449251))) (node (node (node (lf 11745239183) (lf 3547567) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 9298113875234985246772) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609439662223) (lf 9224317870850037137422) (lf 122609439662223) (lf 122609439662223)) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 3408249) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416524441) (lf 13154394180) (lf 12416524441) (lf 12416524441)) (node (lf 9003002017000365523092) (lf 97866601611286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706483601589)) (node (node (lf 17044242358287) (lf 9298077831044803428376) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 9224281838754483224584) (lf 516153) (lf 516153)) (node (lf 67626072629275) (lf 111061680865316) (lf 67626072629275) (lf 67626072629275)) (lf 9372081034554964132026)) (node (node (lf 12416524453) (lf 9297996769550045495326) (lf 12416524453) (lf 12416524453)) (node (lf 50033081294923) (lf 9002686725987477143566) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 135253218738246) (lf 14966972575) (lf 14966972575)) (lf 3178773))))) (node (node (node (node (node (lf 1237129) (lf 3162391) (lf 1237129) (lf 1237129)) (node (lf 11068532865974057410572) (lf 8043708244528061857822) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 129207314784459) (lf 6567734522651896659982) (lf 129207314784459) (lf 129207314784459)) (node (lf 778321) (lf 135253487173706) (lf 778321) (lf 778321))) (node (node (lf 11745353871) (lf 3293509) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740181) (lf 8043708259921224646714) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 9224480000436622770190) (lf 5436465225) (lf 5436465225)) (lf 139104396091627)) (node (node (lf 31337759301653) (lf 3539321) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487963) (lf 13557309514) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641470535) (lf 129752439291926) (lf 52232641470535) (lf 52232641470535)) (lf 139104664461525)) (node (node (lf 52231030431771) (lf 6420178592157042720796) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 7231763265011608305676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 137449960325156) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084829))) (node (node (node (lf 1188989885655154697) (lf 3522845) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1433647) (lf 6715425585324827770924) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 91268994875406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1777825) (lf 9002902918560800620594) (lf 1777825) (lf 1777825))) (node (node (lf 97316511015053) (lf 3539277) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 666609719321985036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027399313) (lf 9002758786880050085908) (lf 14027399313) (lf 14027399313)) (lf 16175161519)) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 5460875831733246869512) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 9224281846451064619030) (lf 135804653068499) (lf 135804653068499)) (lf 136905775538391)) (node (node (lf 270365) (lf 8043564128240474112028) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 90169349013516) (lf 1613893) (lf 1613893)) (node (lf 8191345281055680184474) (lf 107763280150566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345131228))) (node (node (node (lf 221199) (lf 3506473) (lf 221199) (lf 221199)) (node (lf 91882494582086001678942224) (lf 8043681230626878980140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130305886822541) (lf 134149948997646) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547813) (lf 9076707920249398837318) (lf 16443547813) (lf 16443547813))) (node (node (lf 1243039680132481045) (lf 3359067) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 105015642841255) (lf 1098966829294845966) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135158341) (lf 7748515297854340235284) (lf 64327135158341) (lf 64327135158341)) (lf 13577380161132188794928)) (node (node (lf 102265185861787) (lf 7895981161854204739600) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685058221) (lf 7231817306008113594376) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 108861986488346) (lf 5973401625) (lf 5973401625)) (lf 13872528070710125068344)) (node (node (lf 125356406538405) (lf 8043708243428550230044) (lf 125356406538405) (lf 125356406538405)) (node (lf 5839118407) (lf 7748434228663000907788) (lf 5839118407) (lf 5839118407)) (node (lf 16980353243) (lf 8707755006783841157158) (lf 16980353243) (lf 16980353243)) (lf 9445881521099733975230))) (node (node (node (lf 918828892453732493) (lf 3522871) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133602945179827) (lf 7822239241346715402292) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300559) (lf 7748524301755060109326) (lf 114912858300559) (lf 114912858300559)) (lf 136355549839528)) (node (node (lf 1252047977422454807) (lf 3457393) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639449) (lf 11006148641) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 90170020102166) (lf 134704738771141) (lf 134704738771141)) (lf 2007157)) (node (node (lf 103914386186389) (lf 8043492068447412797464) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325103) (lf 135249057988616) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 8707773014585280905242) (lf 16711884953) (lf 16711884953)) (lf 140204713140467)) (node (node (lf 10920724715757726105608) (lf 8043591150937750011934) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399367) (lf 9224038647673139658766) (lf 14027399367) (lf 14027399367)) (node (lf 8523604047) (lf 108864805060676) (lf 8523604047) (lf 8523604047)) (lf 3178761)))) (node (node (node (node (lf 1368207) (lf 3326231) (lf 1368207) (lf 1368207)) (node (lf 130304007577765) (lf 9298122870339612098590) (lf 130304007577765) (lf 130304007577765)) (node (lf 128656686547147) (lf 9002704740385986658318) (lf 128656686547147) (lf 128656686547147)) (node (lf 1056857) (lf 135254024044626) (lf 1056857) (lf 1056857))) (node (node (lf 927837191354318991) (lf 3293511) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460787) (lf 9150566947541339553850) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448785) (lf 7231817312605183361044) (lf 5436448785) (lf 5436448785)) (lf 139104396091597)) (node (node (lf 84628054252200188107210772) (lf 3277179) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949019) (lf 15839010924) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907527) (lf 7305712376390724501526) (lf 65427317907527) (lf 65427317907527)) (lf 9298276040563618513076)) (node (node (lf 87421577519247) (lf 7526983236581629083676) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564833) (lf 81373255860236) (lf 1564833) (lf 1564833)) (node (lf 138003542139035) (lf 7748515306650433257508) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658419804))) (node (node (node (lf 11342585993) (lf 3473695) (lf 11342585993) (lf 11342585993)) (node (lf 11879702671) (lf 7600869300864496861228) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082829) (lf 7453232281387094294542) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925349) (lf 9002920932959310135346) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559501) (lf 3162451) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 882782501436162060) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 111060607123476) (lf 50033618231379) (lf 50033618231379)) (lf 17114685647)) (node (node (lf 3959660571) (lf 5829855753602429288464) (lf 3959660571) (lf 3959660571)) (node (lf 4094124085) (lf 6567680476157833232392) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 7748371185964799000602) (lf 135804116164759) (lf 135804116164759)) (lf 136905775308983)) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 7305658327697637818380) (lf 178126521466949) (lf 178126521466949)) (node (lf 9224371956382669815962) (lf 129753513033766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872510601273245884))) (node (node (node (lf 1946296333) (lf 3522861) (lf 1946296333) (lf 1946296333)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 7305712371992677990414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 581671) (lf 9224471024023693590598) (lf 581671) (lf 581671))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 9932382228) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 9002902902068126203924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16174948529)) (node (node (lf 119859250970779) (lf 9297933711458680799248) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091053) (lf 90169080578056) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 134150754304026) (lf 8120901705) (lf 8120901705)) (lf 16712130745)) (node (node (lf 3154452519) (lf 9298140883638609985564) (lf 3154452519) (lf 3154452519)) (node (lf 14430052551) (lf 9224263826554996965388) (lf 14430052551) (lf 14430052551)) (node (lf 14832803997) (lf 8707809049979369701414) (lf 14832803997) (lf 14832803997)) (lf 1056881))) (node (node (node (lf 25840603766799) (lf 3350935) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053122248883) (lf 8855337974269622157364) (lf 133053122248883) (lf 133053122248883)) (node (lf 122609439695047) (lf 9224263827654508593166) (lf 122609439695047) (lf 122609439695047)) (lf 1941739)) (node (node (lf 100615985504407) (lf 3178869) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 17248337958) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 8707601875600417259542) (lf 121510330671253) (lf 121510330671253)) (lf 1675407239156768852)) (node (node (lf 103914386137229) (lf 7600842268271616311320) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 9076680864566774104072) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 91270471270436) (lf 67626206978075) (lf 67626206978075)) (lf 139105067163867)) (node (node (lf 101716168335525) (lf 7527109338470707314718) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 82472901722126) (lf 114912455598217) (lf 114912455598217)) (node (lf 14967070927) (lf 134153572876356) (lf 14967070927) (lf 14967070927)) (lf 3326217)))) (node (node (node (node (lf 1630375) (lf 3490073) (lf 1630375) (lf 1630375)) (node (lf 130303739076749) (lf 9371927861033094037534) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 7231862345302922264590) (lf 59928551710789) (lf 59928551710789)) (node (lf 1827025) (lf 137454792163436) (lf 1827025) (lf 1827025))) (node (node (lf 26939175837705) (lf 3457353) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 9298276023513268551766) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 7231862348601457147924) (lf 14027448525) (lf 14027448525)) (lf 139104127590573)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 138001394393267) (lf 16778215457) (lf 138001394393267) (lf 138001394393267)) (node (lf 103366625961301253300994070) (lf 7748515298953851863062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9298276040562678857908)) (node (node (lf 122606218076303) (lf 8043492070646436053020) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 9224038646573628030988) (lf 1548449) (lf 1548449)) (node (lf 138003676356811) (lf 7748524313849688014884) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792886373586534460))) (node (node (node (lf 92919001391241) (lf 3195173) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 8855247897879028072492) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629963) (lf 9076545759876487626766) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941733) (lf 9076897060438632464434) (lf 1941733) (lf 1941733))) (node (node (lf 7674638256168252850312) (lf 3293523) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 725160913396727822) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505596499) (lf 135249863294996) (lf 185823505596499) (lf 185823505596499)) (lf 139654084772014)) (node (node (lf 6107160603) (lf 5829873768000938803216) (lf 6107160603) (lf 6107160603)) (node (lf 4094074909) (lf 8707502788712033533960) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 7231871359099246788634) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1144050661371822294)) (node (node (lf 160531650773029) (lf 8043618171436002656284) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924391109) (lf 108861046964236) (lf 116561924391109) (lf 116561924391109)) (node (lf 8389369947) (lf 7231925408891845099558) (lf 8389369947) (lf 8389369947)) (lf 14093889002893577273406))) (node (node (node (lf 42333143965709) (lf 3195187) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9298122878036193493036) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9002812826777043746830) (lf 1695823) (lf 1695823)) (node (lf 16711983305) (lf 9224480033421971603530) (lf 16711983305) (lf 16711983305))) (node (node (lf 116560313417877) (lf 3514795) (lf 116560313417877) (lf 116560313417877)) (node (lf 7010591510958326464662) (lf 10805755926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 9076707892761608142868) (lf 134704738771155) (lf 134704738771155)) (lf 16443662515)) (node (node (lf 51129237069845) (lf 7822320286348798918672) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 7305658325498614562824) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 7748434236359582302234) (lf 14564384969) (lf 14564384969)) (lf 69827377979483)) (node (node (lf 11745435815) (lf 6420241643651337650206) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 6567707501054132387854) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826911) (lf 107764085456946) (lf 1826911) (lf 1826911)) (lf 2105585))) (node (node (node (lf 43433863667727) (lf 3473729) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864371) (lf 7896161325630509187124) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609439694991) (lf 8707809036785230168078) (lf 122609439694991) (lf 122609439694991)) (lf 1925323)) (node (node (lf 118209782161559) (lf 3342709) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 11946696754) (lf 12416622761) (lf 12416622761)) (node (lf 8117540287063797563540) (lf 91269531746326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641320629)) (node (node (lf 8117414157133615939732) (lf 7896026202248525037592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325151) (lf 9076689871766028861448) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694859) (lf 97867541135396) (lf 67626072694859) (lf 67626072694859)) (lf 9372081034555501134042)) (node (node (lf 97318121808009) (lf 8043618172535514284062) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399305) (lf 7453160223793056235534) (lf 14027399305) (lf 14027399305)) (node (lf 17114587351) (lf 115462009143366) (lf 17114587351) (lf 17114587351)) (lf 3457297)))) (node (node (node (node (lf 40133852274697) (lf 3391773) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 7822239234749645635624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59929625468997) (lf 8707601871202370748430) (lf 59929625468997) (lf 59929625468997)) (node (lf 1810641) (lf 7748515314347014651954) (lf 1810641) (lf 1810641))) (node (node (lf 82209907356971112272592904) (lf 3244363) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702859460773) (lf 9127075848) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 9076536755975767752724) (lf 14027432137) (lf 14027432137)) (lf 8855504637150434525356)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610971) (lf 909835985037639750) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804250415315) (lf 9002902903167637831702) (lf 135804250415315) (lf 135804250415315)) (lf 69827109511223)) (node (node (lf 8191210140627843104910) (lf 9371657643955939688476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 6567716507153875517452) (lf 2105529) (lf 2105529)) (node (lf 120410684874907) (lf 9076707901557701165092) (lf 120410684874907) (lf 120410684874907)) (lf 139105067049149))) (node (node (node (lf 900812294652559497) (lf 3326245) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288702993) (lf 7379535393577343860780) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 108861181181966) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443613413) (lf 9076707919149887209540) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3539285) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 10805690382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133055269994707) (lf 7748434233061047418900) (lf 133055269994707) (lf 133055269994707)) (lf 1974385)) (node (node (lf 102815008792731) (lf 8043492064049366286352) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 81372987424776) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 9076545766473557393434) (lf 1777753) (lf 1777753)) (lf 1144050111280234678)) (node (node (lf 125906229502117) (lf 9371783744745506291740) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 134149814779916) (lf 1630279) (lf 1630279)) (node (lf 6241755165) (lf 8707745999584586399782) (lf 6241755165) (lf 6241755165)) (lf 17114816703))) (node (node (node (lf 94568470151309) (lf 3375413) (lf 94568470151309) (lf 94568470151309)) (node (lf 168228903354419) (lf 8043618181331607306286) (lf 168228903354419) (lf 168228903354419)) (node (lf 100948774286038799349235726) (lf 7748515294555805351950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16712081577)) (node (node (lf 47830836387863) (lf 3342701) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 10335035418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 7748326147769501958166) (lf 121510330785941) (lf 121510330785941)) (lf 16846315731)) (node (node (lf 85837127663781805736280084) (lf 6420178589958019465240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 111059801817096) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 9002893898167406329882) (lf 16711885013) (lf 16711885013)) (lf 1702429936701104218)) (node (node (lf 1384489) (lf 8043555122140730982430) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039078920) (lf 7748299121773691174926) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 6376087583) (lf 129754318340146) (lf 6376087583) (lf 6376087583)) (lf 3482023))) (node (node (node (lf 13892722831) (lf 3178821) (lf 13892722831) (lf 13892722831)) (node (lf 64324987297813) (lf 8043618185729653817398) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966972559) (lf 9003074035555431710734) (lf 14966972559) (lf 14966972559)) (lf 68726792233005)) (node (node (lf 14429905047) (lf 3424633) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 13288128545) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834291348) (lf 107762206408726) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104933028053)) (node (node (lf 34636696870935) (lf 7822347312344609701912) (lf 34636696870935) (lf 34636696870935)) (node (lf 516145) (lf 9224317867551502254088) (lf 516145) (lf 516145)) (node (lf 104575551798932480008470554) (lf 115459727441956) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 9298289549712696230074)) (node (node (lf 11342749833) (lf 9371783745845017919518) (lf 11342749833) (lf 11342749833)) (node (lf 6107537483) (lf 9076473702282449567758) (lf 6107537483) (lf 6107537483)) (node (lf 17114587295) (lf 137452242026566) (lf 17114587295) (lf 17114587295)) (lf 3195157))))) (node (node (node (node (node (lf 1368201) (lf 3211543) (lf 1368201) (lf 1368201)) (node (lf 11068532865973856010252) (lf 9298086841542593069086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129207314800843) (lf 7231817309306648477710) (lf 129207314800843) (lf 129207314800843)) (node (lf 1056863) (lf 137452510462026) (lf 1056863) (lf 1056863))) (node (node (lf 13892837519) (lf 3342661) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025331) (lf 8043735281518988918842) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965263) (lf 82473304375316) (lf 7583965263) (lf 7583965263)) (lf 139104127639757)) (node (node (lf 48929945329673) (lf 3187075) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624059232283) (lf 13557047370) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003847) (lf 134150485868566) (lf 65426781003847) (lf 65426781003847)) (lf 139104664461493)) (node (node (lf 86441664369572614550798358) (lf 6641539521041959993372) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 7453124193896525578252) (lf 1564861) (lf 1564861)) (node (lf 121510733439131) (lf 7305712384087305895972) (lf 121510733439131) (lf 121510733439131)) (lf 68727732019293))) (node (node (node (lf 1188989886728896521) (lf 3359007) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11142112670088899641358) (lf 6862999537914772619308) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114897932) (lf 6567788565847425204238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105553) (lf 9224263847445717893170) (lf 2105553) (lf 2105553))) (node (node (lf 114908697059469) (lf 3359055) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 9395511308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948497) (lf 97866467393556) (lf 16174948497) (lf 16174948497)) (lf 17114734799)) (node (node (lf 2080612379) (lf 3473791) (lf 2080612379) (lf 2080612379)) (node (lf 1126003273486450842) (lf 5534662808028219293704) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122609976631447) (lf 9224317875248083648534) (lf 122609976631447) (lf 122609976631447)) (lf 136905775538359)) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 7453223273088327909388) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675162) (lf 108862791794726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196))) (node (node (node (lf 614415) (lf 3522857) (lf 614415) (lf 614415)) (node (lf 11879702701) (lf 8855337969871575646252) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 135249460641806) (lf 130306960629901) (lf 130306960629901)) (node (lf 15369543845) (lf 9224281872839343685702) (lf 15369543845) (lf 15369543845))) (node (node (lf 1243039680132513813) (lf 3391835) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 105015642841239) (lf 1107974028549603342) (lf 105015642841239) (lf 105015642841239)) (node (lf 46734814781461) (lf 9076680871163843870740) (lf 46734814781461) (lf 46734814781461)) (lf 1974509)) (node (node (lf 119857371906203) (lf 8043555114444149587984) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058205) (lf 7748326140072920563720) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 111061009776666) (lf 5973385289) (lf 5973385289)) (lf 16712130805)) (node (node (lf 125356406571173) (lf 8043744272225569259548) (lf 125356406571173) (lf 125356406571173)) (node (lf 1468220762757857351) (lf 9002812825677532119052) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 9002902911963730853926) (lf 14832853149) (lf 14832853149)) (lf 1056895))) (node (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 8043618184630142189620) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448519) (lf 8707754993589701623822) (lf 14027448519) (lf 14027448519)) (lf 131956697792680)) (node (node (lf 1252047979033067543) (lf 3482023) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825541145) (lf 11140382753) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 7231862349700968775702) (lf 119311307415701) (lf 119311307415701)) (lf 68727597867093)) (node (node (lf 121506572230805) (lf 9297870665461944008728) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325087) (lf 137448081276936) (lf 12819325087) (lf 12819325087)) (node (lf 9150562459341049888920) (lf 8707809043382299934746) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204713140459)) (node (node (lf 10920724719606218145800) (lf 6863008537417445982238) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 5682272792713718054926) (lf 14564270279) (lf 14564270279)) (node (lf 6375989279) (lf 111063828348996) (lf 6375989279) (lf 6375989279)) (lf 3211529)))) (node (node (node (node (lf 1630351) (lf 3408153) (lf 1630351) (lf 1630351)) (node (lf 130304007577741) (lf 8855419026968287068190) (lf 130304007577741) (lf 130304007577741)) (node (lf 128657491853515) (lf 9076491716680959082510) (lf 128657491853515) (lf 128657491853515)) (node (lf 106390194915959185433296928) (lf 137453047332946) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 9298140900131284402234) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965257) (lf 7748326146669990330388) (lf 7583965257) (lf 7583965257)) (lf 139104396091565)) (node (node (lf 84628054252200188107210760) (lf 3342715) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 16375881844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641372183) (lf 7453286328980669349910) (lf 52232641372183) (lf 52232641372183)) (lf 9298276040563618382004)) (node (node (lf 105014032031895) (lf 7600770212876601507868) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105535) (lf 7231790286609372577804) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 9002893903664964468772) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672658419772))) (node (node (node (lf 13490069641) (lf 3490079) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 7822230229749414133804) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849541) (lf 7748380186566983991310) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990885) (lf 9076707909254282559538) (lf 1990885) (lf 1990885))) (node (node (lf 6493974569610265067656) (lf 3195219) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772796951) (lf 891801246301208588) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522266157846528083) (lf 115458653700116) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17114685615)) (node (node (lf 6107144219) (lf 6420151563962208682000) (lf 6107144219) (lf 6107144219)) (node (lf 4094124077) (lf 7231763262812585050120) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 9002749782979330211866) (lf 135804653068487) (lf 135804653068487)) (lf 140204310421719)) (node (node (lf 1319065) (lf 7600896313666168111132) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 9076545758776975998988) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 134151559610406) (lf 1810525) (lf 1810525)) (lf 2089087))) (node (node (node (lf 5167521805) (lf 3359023) (lf 5167521805) (lf 5167521805)) (node (lf 11879686289) (lf 9298077842039919706156) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 7453286324582622838798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712081637) (lf 9224480031222948347974) (lf 16712081637) (lf 16712081637))) (node (node (lf 98966516727957) (lf 3440993) (lf 98966516727957) (lf 98966516727957)) (node (lf 135801968418967) (lf 909815645347594260) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632852) (lf 9224263830953043476500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577896691)) (node (node (lf 1286173) (lf 7379508356586416799760) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 9076536749378697986056) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 135250265948186) (lf 5973286937) (lf 5973286937)) (lf 16712114393)) (node (node (lf 3691323431) (lf 9371927859933582409756) (lf 3691323431) (lf 3691323431)) (node (lf 14430101703) (lf 5534689832924518449166) (lf 14430101703) (lf 14430101703)) (node (lf 16980353229) (lf 9002956955159259398182) (lf 16980353229) (lf 16980353229)) (lf 2105599))) (node (node (node (lf 43432789811215) (lf 3375425) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053390684339) (lf 9150485879449511854132) (lf 133053390684339) (lf 133053390684339)) (node (lf 13893198023) (lf 7748542316153569624078) (lf 13893198023) (lf 13893198023)) (lf 16846266603)) (node (node (lf 118208171548823) (lf 3228021) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 891803996489564198) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206549) (lf 9002749780780306956310) (lf 134705007206549) (lf 134705007206549)) (lf 1675405039931916340)) (node (node (lf 121506572181645) (lf 7379508360984463310872) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 7453376393276635529224) (lf 17114325175) (lf 17114325175)) (node (lf 67626341195859) (lf 6567788577942053109796) (lf 67626341195859) (lf 67626341195859)) (lf 139105067032763)) (node (node (lf 11342766245) (lf 7600896314765679738910) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 6567716508253387145230) (lf 14564270277) (lf 14564270277)) (node (lf 17114587355) (lf 135253084520516) (lf 17114587355) (lf 17114587355)) (lf 3211535)))) (node (node (node (node (lf 891803995751956616) (lf 3522841) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 130304812884109) (lf 9298275992726942973982) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 7305649321597894688782) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105567) (lf 135256305746036) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 3490121) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 88520082333708) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 7305649324896429572116) (lf 14027448521) (lf 14027448521)) (lf 139104127393965)) (node (node (lf 101715094446217) (lf 3441021) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393243) (lf 16778535034) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215151126) (lf 9076680872263355498518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 7010483411371519295630) (lf 8855148809891132719132) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 5682272791614206427148) (lf 2105533) (lf 2105533)) (node (lf 122610245001371) (lf 9002902910864219226148) (lf 122610245001371) (lf 122610245001371)) (lf 139105067245805))) (node (node (node (lf 110511187435657) (lf 3227941) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 9150395803058917769260) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849485) (lf 9224119712466432475150) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 9224480020227832070194) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252833928) (lf 3342675) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 738678859104550926) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 137448886583316) (lf 120410953392339) (lf 120410953392339)) (lf 131957100495022)) (node (node (lf 50031738740763) (lf 6862891436130552741904) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 9002650693891923230728) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 7305658335394219212826) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1144050661371822262)) (node (node (lf 160532187643941) (lf 8855274910680699322396) (lf 160532187643941) (lf 160532187643941)) (node (lf 125358017413317) (lf 111060070252556) (lf 125358017413317) (lf 125358017413317)) (node (lf 6241869853) (lf 8707664934791293583398) (lf 6241869853) (lf 6241869853)) (lf 14093889002893308837950))) (node (node (node (lf 42334217707533) (lf 3277107) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 8855419034664868462636) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 9076599803072016171022) (lf 43435743043599) (lf 43435743043599)) (node (lf 16711983273) (lf 9076861049233799479378) (lf 16711983273) (lf 16711983273))) (node (node (lf 954862087519273109) (lf 3539297) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9076653869361651925142) (lf 1062938032812687382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 9224317874148572020756) (lf 119311307530389) (lf 119311307530389)) (lf 16846348531)) (node (node (lf 33537051025421) (lf 5829873772398985314328) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 97865662087176) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 9002812833374113513498) (lf 16711885015) (lf 16711885015)) (lf 69827377979451)) (node (node (lf 12282306727) (lf 6641602572536254922782) (lf 12282306727) (lf 12282306727)) (node (lf 40136939708425) (lf 7231790287708884205582) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376087639) (lf 108863597101106) (lf 6376087639) (lf 6376087639)) (lf 3318163))) (node (node (node (lf 9961593105864873607183) (lf 3506497) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 29140480991253) (lf 8855392017465150701620) (lf 29140480991253) (lf 29140480991253)) (node (lf 13893197967) (lf 9002956941965119864846) (lf 13893197967) (lf 13893197967)) (lf 16846250187)) (node (node (lf 12282224791) (lf 3252619) (lf 12282224791) (lf 12282224791)) (node (lf 12416622745) (lf 13153894433) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406036) (lf 7231871356900223533078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576213)) (node (node (lf 8117414157133615939724) (lf 8043618169236979400728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9371806279240076607646) (lf 7748542312855034740744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 50033349713947) (lf 107763145932836) (lf 50033349713947) (lf 50033349713947)) (lf 9372081034555501134010)) (node (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 7969930299079227113608) (lf 7748308128972945932302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14967038111) (lf 129755660517446) (lf 14967038111) (lf 14967038111)) (lf 3490065)))) (node (node (node (node (lf 40134926016521) (lf 3440925) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025420) (lf 8043618178033072422952) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551661581) (lf 9002749776382260445198) (lf 59928551661581) (lf 59928551661581)) (node (lf 1810593) (lf 9076680887656518287410) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072140) (lf 3375437) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702322458773) (lf 9127862280) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 91269397528596) (lf 16174948557) (lf 16174948557)) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001260109979) (lf 1107994370789785670) (lf 138001260109979) (lf 138001260109979)) (node (lf 119311441748119) (lf 7748542320551616135190) (lf 119311441748119) (lf 119311441748119)) (lf 8121147447)) (node (node (lf 8191210140627843072142) (lf 8043537106642709839900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 7748308127873434304524) (lf 1450145) (lf 1450145)) (node (lf 138003407855771) (lf 9002956954059747770404) (lf 138003407855771) (lf 138003407855771)) (lf 139104664527069))) (node (node (node (lf 122893) (lf 3211559) (lf 122893) (lf 122893)) (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323533) (lf 111060204470286) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676933) (lf 9224317900536851087428) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 17248141326) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055538430163) (lf 9002812830075578630164) (lf 133055538430163) (lf 133055538430163)) (lf 1657395039200706640)) (node (node (lf 120407194837147) (lf 6641602564839673528336) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 6051207670890045292552) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 9224119719063502241818) (lf 5973401685) (lf 5973401685)) (lf 2039929)) (node (node (lf 98967590600869) (lf 8043681221830785957916) (lf 98967590600869) (lf 98967590600869)) (node (lf 47834058006599) (lf 135249326424076) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369885) (lf 9002893904764476096550) (lf 8389369885) (lf 8389369885)) (lf 17114783967))) (node (node (node (lf 112160656195725) (lf 3424565) (lf 112160656195725) (lf 112160656195725)) (node (lf 168229171789875) (lf 9297996778346138517550) (lf 168229171789875) (lf 168229171789875)) (node (lf 12322848423588720590862) (lf 8707745986390446866446) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16174882985)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 10805788698) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 8707556839604143472662) (lf 134704470319301) (lf 134704470319301)) (lf 16846315699)) (node (node (lf 85837127663781805736280076) (lf 6862900447727854010392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 115457848393736) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 9076680874462378754074) (lf 14564368537) (lf 14564368537)) (lf 13946306041455445753914)) (node (node (lf 22542605918217) (lf 8043564129339985739806) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 8707529813608332689422) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376054863) (lf 134152364916786) (lf 6376054863) (lf 6376054863)) (lf 3514795))) (node (node (node (lf 96217938927759) (lf 3195205) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 9297996782744185028662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191291231262545068174) (lf 9076861011850404134926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1639378441600868428)) (node (node (lf 963870386419859607) (lf 3449251) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622809) (lf 13288874054) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (lf 139104933028021)) (node (node (lf 52228882915351) (lf 9298113859841822457880) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 5534662810227242549260) (lf 466993) (lf 466993)) (node (lf 104576584825608357357961242) (lf 129753378816036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9372076526007534436538)) (node (node (lf 6789194545579406164104) (lf 8043681222930297585694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 9224047654872394416142) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9371950412022486253726) (lf 115462277578826) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277077))))) (node (node (node (node (node (lf 1630345) (lf 3277079) (lf 1630345) (lf 1630345)) (node (lf 90673421238059478307602444) (lf 8043735266125826129950) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053962173398221003) (lf 7305604285601620901902) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 761945) (lf 129756465823826) (lf 761945) (lf 761945))) (node (node (lf 13892968591) (lf 3211591) (lf 13892968591) (lf 13892968591)) (node (lf 103915996995749) (lf 8043744288718243676218) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465169) (lf 7231799298206673846292) (lf 5436465169) (lf 5436465169)) (lf 130307900154029)) (node (node (lf 48932092846101) (lf 3219847) (lf 48932092846101) (lf 48932092846101)) (node (lf 67624193450035) (lf 14093533217) (lf 67624193450035) (lf 67624193450035)) (node (lf 47834326425623) (lf 135249997512726) (lf 47834326425623) (lf 47834326425623)) (lf 139104664330421)) (node (node (lf 86441664369572614550798350) (lf 6862900449926877265948) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 9002650696090946486284) (lf 1564857) (lf 1564857)) (node (lf 138003542139083) (lf 7305793448880598712356) (lf 138003542139083) (lf 138003542139083)) (lf 68727732019261))) (node (node (node (lf 1188989886728962057) (lf 3408159) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1360121175480778766) (lf 7379508371979579588652) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 114912724082885) (lf 7231871352502177021966) (lf 114912724082885) (lf 114912724082885)) (node (lf 1712289) (lf 7748542335944778924082) (lf 1712289) (lf 1712289))) (node (node (lf 97316510998665) (lf 3457359) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857884217955877012) (lf 10805673996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855378520966094717072) (lf 107762072190996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17114734767)) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 6051171642093026263048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804116164807) (lf 6125057707475405668378) (lf 135804116164807) (lf 135804116164807)) (lf 140204444672215)) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 91268860657676) (lf 178125984563269) (lf 178125984563269)) (node (lf 9224371956933029609626) (lf 111061815083046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124))) (node (node (node (lf 614427) (lf 3391789) (lf 614427) (lf 614427)) (node (lf 11879702697) (lf 9150485875051465343020) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132676) (lf 137448483930126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974919) (lf 9224434995226674561094) (lf 974919) (lf 974919))) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322675) (lf 1125988427059118094) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135158293) (lf 7453376399873705295892) (lf 64327135158293) (lf 64327135158293)) (lf 1974481)) (node (node (lf 981886983952629915) (lf 8855211853688846254096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091061) (lf 8707556831907562078216) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 115459056353306) (lf 8120901717) (lf 8120901717)) (lf 136905775554777)) (node (node (lf 1368103) (lf 8855419025868775440412) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9076599801972504543244) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832804045) (lf 7748542329347709157414) (lf 14832804045) (lf 14832804045)) (lf 1056893))) (node (node (node (lf 2080514063) (lf 3391803) (lf 2080514063) (lf 2080514063)) (node (lf 102266796671155) (lf 9297996781644673400884) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858267791) (lf 9002902898769591320590) (lf 114912858267791) (lf 114912858267791)) (lf 136354744303784)) (node (node (lf 1252047979033116695) (lf 3506545) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639529) (lf 11141390374) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771093) (lf 7305649325995941199894) (lf 134704738771093) (lf 134704738771093)) (lf 68727597867061)) (node (node (lf 103914386186381) (lf 6641602569237720039448) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 7453367386077380771848) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 9076743924857162055706) (lf 1794139) (lf 1794139)) (lf 140204713140443)) (node (node (lf 10920724719606218129416) (lf 8043600158137004769310) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512009) (lf 6051207674188580175886) (lf 13490512009) (lf 13490512009)) (node (lf 8523603999) (lf 115461874925636) (lf 8523603999) (lf 8523603999)) (lf 3260681)))) (node (node (node (node (lf 1368215) (lf 3424537) (lf 1368215) (lf 1368215)) (node (lf 103915460010125) (lf 9150566932148176764958) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491869899) (lf 6125057700878335901710) (lf 128657491869899) (lf 128657491869899)) (node (lf 1827037) (lf 134156257230956) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 3408201) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 9371927876426256826426) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 9002704743684521541652) (lf 5436416017) (lf 5436416017)) (lf 132507057627309)) (node (node (lf 84628054252200188107194376) (lf 3375485) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 16509747233) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426780905495) (lf 7748434234160559046678) (lf 65426780905495) (lf 65426780905495)) (lf 9150688575524852891828)) (node (node (lf 122606218076311) (lf 7822131141761518780444) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548473) (lf 7453151215494289850380) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 9076680879959936892964) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792889672658288700))) (node (node (node (lf 11342651529) (lf 3522847) (lf 11342651529) (lf 11342651529)) (node (lf 12819226767) (lf 7896017206044386557996) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 8707610878401625505806) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990891) (lf 9002956961756329164850) (lf 1990891) (lf 1990891))) (node (node (lf 7674566190327676371080) (lf 3227987) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680279) (lf 1098966829160628236) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823237144659) (lf 129752305074196) (lf 185823237144659) (lf 185823237144659)) (lf 17114456239)) (node (node (lf 50031738724379) (lf 7600743184681767469072) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 7305550239107557474312) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 9076536759274302636058) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310421687)) (node (node (lf 1319057) (lf 7822257242551085383708) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 97865930522636) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 135251071254566) (lf 6241869909) (lf 6241869909)) (lf 14093889002893577470014))) (node (node (node (lf 3020136461) (lf 3326257) (lf 3020136461) (lf 3020136461)) (node (lf 16174686381) (lf 8043708252224643252268) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 7748434229762512535566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175112393) (lf 9076897073632771997770) (lf 16175112393) (lf 16175112393))) (node (node (lf 116558702772373) (lf 3473761) (lf 116558702772373) (lf 116558702772373)) (node (lf 135802505322663) (lf 1125988427461771284) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 7748542319452104507412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16846332147)) (node (node (lf 15944730714125) (lf 7822230214356251344912) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298010295745849426076) (lf 91268592222216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901657) (lf 137449289236506) (lf 8120901657) (lf 8120901657)) (lf 9445854497302812229816)) (node (node (lf 1324087980348211239) (lf 6862945487022662680606) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570236615) (lf 6051198666989325418510) (lf 117661570236615) (lf 117661570236615)) (node (lf 14832738461) (lf 9076743931454231822374) (lf 14832738461) (lf 14832738461)) (lf 2105597))) (node (node (node (lf 43433863553039) (lf 3408193) (lf 43433863553039) (lf 43433863553039)) (node (lf 133053390700723) (lf 7822338320538517733428) (lf 133053390700723) (lf 133053390700723)) (node (lf 113813078204559) (lf 9002920913168100835342) (lf 113813078204559) (lf 113813078204559)) (lf 15906726091)) (node (node (lf 12282175639) (lf 3277173) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1107976778603741222) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 9076536757075279380502) (lf 134704470204565) (lf 134704470204565)) (lf 1675407238955171892)) (node (node (lf 121508719730829) (lf 7822230218754297856024) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 8707754990291166740488) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195851) (lf 7305658340891777351716) (lf 67626341195851) (lf 67626341195851)) (lf 140204578857179)) (node (node (lf 11879653543) (lf 7822257243650597011486) (lf 11879653543) (lf 11879653543)) (node (lf 119310502109321) (lf 7231799294908138962958) (lf 119310502109321) (lf 119310502109321)) (node (lf 14967070879) (lf 137452107808836) (lf 14967070879) (lf 14967070879)) (lf 3408145)))) (node (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 6641602578033813061672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710733) (lf 7453223274187839537166) (lf 59928551710733) (lf 59928551710733)) (node (lf 1826977) (lf 137455329034356) (lf 1826977) (lf 1826977))) (node (node (lf 44533509398537) (lf 3539273) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025301) (lf 137449759055994) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948559) (lf 7748371182666264117268) (lf 16174948559) (lf 16174948559)) (lf 9298240007368016167116)) (node (node (lf 119307280490633) (lf 3473789) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276699) (lf 16778272890) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215052822) (lf 7453376400973216923670) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523817079)) (node (node (lf 8191075032088930599054) (lf 9150296715071022415900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 6124994649384040972300) (lf 1515697) (lf 1515697)) (node (lf 138003676356763) (lf 9076689887159191650340) (lf 138003676356763) (lf 138003676356763)) (lf 139105067245757))) (node (node (node (lf 110512261177481) (lf 3260709) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 9297969755648862617644) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871693) (lf 97866064740366) (lf 130305886871693) (lf 130305886871693)) (node (lf 1876165) (lf 9002902928456405270596) (lf 1876165) (lf 1876165))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 747686058359308302) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361361107) (lf 7231925398996240449556) (lf 133605361361107) (lf 133605361361107)) (lf 139654084542638)) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 9076437670186895654920) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 7453232287984164061210) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1117028513516011702)) (node (node (lf 160532187676709) (lf 9150422815860589019164) (lf 160532187676709) (lf 160532187676709)) (node (lf 125358554284229) (lf 115458116829196) (lf 125358554284229) (lf 125358554284229)) (node (lf 6241820749) (lf 9076599816266155704358) (lf 6241820749) (lf 6241820749)) (lf 17114816759))) (node (node (node (lf 112711552868493) (lf 3309875) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 9150666019036560490540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104534031) (lf 9224173755661961019406) (lf 52232104534031) (lf 52232104534031)) (node (lf 15369576617) (lf 9224471030620763357266) (lf 15369576617) (lf 15369576617))) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1098966829831716886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330785989) (lf 84672461881366) (lf 121510330785989) (lf 121510330785989)) (lf 16577880275)) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 107761266884616) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 7748515301152875118618) (lf 14564384921) (lf 14564384921)) (lf 68727731871803)) (node (node (lf 12282355879) (lf 6862963501421172195358) (lf 12282355879) (lf 12282355879)) (node (lf 99135164195684672269221896) (lf 7305577264003856629774) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6376087631) (lf 111062620389426) (lf 6376087631) (lf 6376087631)) (lf 3350935))) (node (node (node (lf 10671497359) (lf 3522881) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 9150539922645040398388) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966972615) (lf 9076743918260092289038) (lf 14966972615) (lf 14966972615)) (lf 1941613)) (node (node (lf 14429708439) (lf 3375481) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 13154656324) (lf 16711622837) (lf 16711622837)) (node (lf 9002984002601856041108) (lf 9002758787979561713686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576181)) (node (node (lf 8117414157133615890572) (lf 7822320290746845429784) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516157) (lf 9076707886164538376200) (lf 516157) (lf 516157)) (node (lf 67626072694811) (lf 108862657576996) (lf 67626072694811) (lf 67626072694811)) (lf 9372081034555501002938)) (node (node (lf 101716168319113) (lf 9150422816960100646942) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 8707538820807587446798) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 134153707094086) (lf 17114587343) (lf 17114587343)) (lf 3522833)))) (node (node (node (node (lf 40134926082057) (lf 3473693) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763625100) (lf 6641611587432091074604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 9076536752677232869390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1777873) (lf 7453376416366379712562) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072136) (lf 3457357) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 6936804533563976614036) (lf 1125988426656464904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 7231871355800711905300) (lf 14027432081) (lf 14027432081)) (lf 17114734827)) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855787295844221082) (lf 1126029660020228204) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804250415303) (lf 9002920917566147346454) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351)) (node (node (lf 1318945) (lf 6641602571436743295004) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 84671790792716) (lf 2105521) (lf 2105521)) (node (lf 138003407790235) (lf 9076897052742051069988) (lf 138003407790235) (lf 138003407790235)) (lf 139104664527037))) (node (node (node (lf 221197) (lf 3309863) (lf 221197) (lf 221197)) (node (lf 7583703081) (lf 8855274919476792344620) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 115458251046926) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676901) (lf 7748542346939895201862) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 801729253887852558) (lf 135802102669491) (lf 135802102669491)) (node (lf 133055538446547) (lf 9076599806370551054356) (lf 133055538446547) (lf 133055538446547)) (lf 13577380161132188794928)) (node (node (lf 120409073885339) (lf 6862963493724590800912) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 82472499068936) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 97866870046746) (lf 5973401673) (lf 5973401673)) (lf 13872528070710259515480)) (node (node (lf 1026919682631073957) (lf 8043699236229295472668) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5302198343) (lf 137448349712396) (lf 5302198343) (lf 5302198343)) (node (lf 14832853205) (lf 9224254833649393369126) (lf 14832853205) (lf 14832853205)) (lf 17114783935))) (node (node (node (lf 112161729937549) (lf 3506485) (lf 112161729937549) (lf 112161729937549)) (node (lf 168229171806259) (lf 9371783754641110941742) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858300615) (lf 9076680867865308987406) (lf 114912858300615) (lf 114912858300615)) (lf 16711753897)) (node (node (lf 47832447049751) (lf 3375473) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 17248239642) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 9076491721079005593622) (lf 117112149942421) (lf 117112149942421)) (lf 16309182643)) (node (node (lf 85837127663781805736230924) (lf 7600770210677578252312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 129751499767816) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 9076689881661633511450) (lf 16711885001) (lf 16711885001)) (lf 1702428837122097210)) (node (node (lf 26940786647049) (lf 6862999530218191224862) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 9002677718788222386190) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604055) (lf 135251876560946) (lf 8523604055) (lf 8523604055)) (lf 3547567))) (node (node (node (lf 113810124972175) (lf 3227973) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 8043681238323460374586) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 9076897040647423164430) (lf 1712209) (lf 1712209)) (lf 1639371844329504812)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 9150418326558640242840) (lf 17248600134) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587207) (lf 111060741341206) (lf 48934106587207) (lf 48934106587207)) (lf 136905641205941)) (node (node (lf 34636696870927) (lf 6198817663272125448220) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056825) (lf 6124958620587021942796) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357895706) (lf 134151425392676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2072701)) (node (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 6051225688587089690638) (lf 120410416455883) (lf 120410416455883)) (node (lf 778333) (lf 129755928952906) (lf 778333) (lf 778333)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p34078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a40cb419b8352066a3e1c7cd0f851ea63e787a88f4f1f3c3d347a58f9e1e923d1c7cf0f4523460d78fae90e30d2446841e583ca0e0c438884191fa210243bc3830c1a23ec43b486d90da0e0a7a1c38310f221da426c91f10990b4639a82d11e853ede2b3840c9f6b16743b94e7d8b36103a485c8dd12151d863b08e7d09653ece036806f13b93e0e0d180bb05ca043a40ac10f07b23e0c40a4fb18dea1c0c318411f849a02c2017c02f023d3ebe252825501653eb61a687a892d7124c4b54fab8936170431446c18f961b027d4c1ad01da06727d3c4a301613e9638385c90f4d3e8e3e782f70dfa1d3a0bbc1ab02ed3e8636c84be9f3f0ce43c84f3d8c6e3cf27cec63d07693e6e307861308993e662a985f1092a18a27cbc66b0d713d5e1d28489084906263068f5703113e560d1832f025e056a7aac61d0c1e0d947aa4f938d2a3d3a7c8c54301b6042a7c7c1a700a616ec0af4f8d83460cdc028815e997309dc13d8cb89f171b4427084bc8fe70ba42a7860d0fe6042a7c4c55702393d861f08f609f0f0b9c0f34f85886201727c1c879112d3e0605d85b91e993dfe47387f591a61fd27bec2410922027220fc5b1083d3dee2cd840c9ef313bc1db4f778d9a3dd631a86309ee71f4c3e886250c2a11f41e486609ce7190c7394f71923220864698820951f1b3431849cd8da618c24ddc6410c61266e54789cd137604d44cd4a8f9ee227ec0948a8e905f0eb422847df8fbe20ba741c63b0d311b0e74186c29ee304bc0938a129edf0c2c7324f6d8fa61f34358480d834620327b5c54703460ba405d880d821e20340ad4f698c8a0ee27b3c645076d3d360d28f4c9ecb0e0c0868871101f23f44074f6390e20e0a7b0c6370cc13d7e3e987cd0c4a3bac35b4edd8d6e0e7c1c68edc90c7069408780a1101e23f43f842bb92060aec3ef886290c3247c4304f5d9202204e46988129eb719ac35840f381e63a827acc33902bd3d5e41288c88fe7203c47e88cc8fb71f6c3f94f55800206727a9c6d70979209648f88249ea300c40748ea09e9f18f41dc4f4d821e20340af4f4b895e3d26731825a9e8f3cb41d44f458c86070a7a1c5310e653d0614e8643019a00bc0e14f3589de3cd279fc81b074d3cf61f883b491c70eac40dcf2d03691fde3ef87f6901b206c489880c91271f6c471471391ca224a386c7130c5a1c3279dc3a31e7302dc27d48458fbe211279bc1fb03813cd632083b89e67090424886c29223244c4884f3187563cbe44287d7036d3cb641c8883918e220a795c6d10c613ca63ef88149e4f00247504f25864609ba791c6df04dd3c8636e831d04dd3c7e18e81428fc724143f14f1d873e0e34009800d04613c6e13d81b69e3315cc2584f178fa61f3431586b09e2b1f342fb86289e2716d42ea8ee09e23092c0dc81fc9e1f0e0c3a087d910e13bee24d8efa9dc33b840af4eeb8c2a1f347754f0d8c6e0ee2785c6d904dd3c263e285af0eb22476306891d0f613c1e3068e89123b3b4c46447e18fc224747444f0583560cfc1b083a09dcb0da47724ef19de2168a781c64503853c0631c81c29dff1b74135495b80de01b44ad4efd848a087277dc3ad07e93be62ac84f49ddb12542f58ef51dda18a41ff8ef78ab20ee277ac5bf0b820ee24b5c3ff08f9257e4af806b12d521be437838292e714244b94ef3841e0712776c4951dda18a2778c4b909761b6c2d34eef87fe113276aced507053bb61ef847c9dd711f433986b29dd30b4c16c8ee78db209b2772c1d104da1b640ea82d89dc71b543994e618a823b8247dc7df11a907460e882d2900b398440247d98fb223ea770c60d1036244c4654edf9d760562423c913108d3b760e9823091a306ac2e7805902e922de48988b68fbb1f74468860c9db7184423e4ed987920052450c8d311413b5e1c18e891dab21b4769c91f12393b464838804902f23d440b4ecf8c6e0eda766c31905861b741374ecb8c8a0712764c33d04d9217647e885c9d8f1b543184ec583723b0e1a182a09d8319b475fc6330c613af631f8645088d04660d68118832b06a40ca4ebb90420e0c3ee88749d7319c411687bb0d713ade3dd86b295d72b9c57583a09d6b19d43184eb385de0332758c361063d3abe14981eb03853a9e0668ea701a53ab6259889b91362012755c2f91d4d3aa636486b49d4f15747504ea58dba18c2751c1ad0ac2047a750c1ad023d3a7e0098d929d3b06a41b281949d3720ec4574e918daa3a4274cc675081d3a5e29384be9d2b1b747474865923e2192749c673081d3a463228e8f8ce218c2746c7b70e75107e1fc841e9d171edc33886b08f6b1f142f187b49d131f143da4e879226206a742c7cb0d823a0e1c188e311ca21ca740c4df097939fe36b84be9cfb22bc484c8f5121139ee1f083ce9cf3190c3184e778db218c273ac6d904d522f648f88bc914b247c45248b389621f5645986ef0faa23c2739c29d0389201e46e88069117231c44547ed920e1fb2738c31f0ee939be36d86309137241c456483b91ea226a3ebc7d7107539b621883b89cd721ec45547f9920a1fe2734c25d1cc612c2733c8c7116522c646e88b09ccb12cc12f8e639166231c42b4e61920e214a72fc851106324144184e5d84ee097242ac8dd10a9396e1d3889910f7241443d4887920e221a41ec90710793966246823f0d81) (ReplayFast.packedGroup 6 0x5124c0c98113b604bc4eb4aeb82ba18967be87db103d0e7e174854f0e821b0444988fe87371b7c136439592121d7a1c6c0870fa61f441cf839b072a0e3457f8edd15d6002c3124edd810e1f4c3e88663001a021c3e987cd1ee63b7257fc0870fa61f443e686630cc22bfc00683c91db92bfe3258afe9d1f0ac412d46258cc6074c7af46158daa3a3a168ca8d024e272a043c62b0fa61f3435986b105a2189430a8f1d010d3bae3ec88c89623130c1d44abd90aa096a310c16100c10b4655e862d0c561f4c3e690670d662bfc83582d10c8e2c42168c7d10f9a188430a82d095bf15dc7b7467f919e19fa55ec62b1dd63dec55e804315bd2af678b847515793bae78b84750c4a18b478b83ff097e3db431587d30fa21f343108615079a14dc775873503ae41aa83ac9f113ca03744ae49fb8ea627ea7b6c62b20ea3db283bc431081541d631587d30c4a004483a800f20d63baa83ac62b0fa61f34005906b0d6541ce0c287df0c1941c613d81b4810f021c23e506f8cd61b34832506d8cd618c2835c7d30f9a0e7c1c6823108ea1ac2834c4fb09753cbe79783a6a0cf1f4c3e6846d0d61419631d8630a0c7130c25650618c7e18c282fc91110e93dfe7888f7f1ef941762b984b2a0b70ffc2d050598c962baa82bc66f086e102a82ac66f08150df60d388cb11921f6c407809f06fa043a0b8c17102ea0d1406850538b7e169a828c6dd2081413e1a4821ca09b00e417c8120a09715642a883cea0930f7c1db50478db6167425e5045898240a2821c65f0e1d4106146826ca07f130425d503d8c7218c281dc59d202540e6059805ea06f114c35c5035868609141d050338efa1dd42e190229d6f19c41168eb68e0f1b3c383877aa063130c3774ca38986328a7edc6dd050e3f6a624c55d02392cae62483d516553fe62848ff89dab3b543d9429583f20a547a2411f893e047a817c013001a303a816c013001a30b2815c883075540a620983aaa04f1b6c25e84bb0a32163a812c77d0ee60d043d55023868e1eaa178c2f10e9d4086810805c85b70ad412f42d785b60e1c16b50218692086280fc63707c20ed280ec4db0979406e32084dd077140663388fe0a02f0bec3a7458f8b06163c31450158c820ed2809c6db097d4046051805a9f0705844ad8145019e034c18a831b03523e0a807c6711ffd4036138825aa0170c744ad500987120e5c11481ef200f0b540ec49bb8ce226ea6adcd5b098e322a802c145035605a431450038e9e19a2800c4c7095d3ffe3678f749ffb0ad47ef4ffb87e23b3a7fcc2b701cd1de617488768eef1de431787769fef07740d94ff589260ed25f7c00d00222fba7f9c07701d206727f8c8ad1fdf3b440734fed916212ca7f5c7d91245229e45388ca9fd318dc76783b50aa2171c3144fe78cca198417d8fe58aaa1d3a7f1c5670965219e433886e9fc318dc3184fdf84ee096a7eecf130f65236e12d885911b53f6e189826c9fa70c547e94fd9852a07ac7a24fd784f2096a7eac49f01653f4e18d83a09fa3158c0684fcf853207127e6c7630c613f2e46688509f9311041dc4fc790b2096a7e2c36b03393f0e20983a69f830a447704fbf8a0a14246734fbd882613141d54fbb9cce20e27dcc34b0f553ebe13a8f9e9f5b131476f4fa984ee3e7e12d8f919cbe06da7c1c2f507413e0643f8f6b919e1a024ddc6cf1375257e338895e9eb30cf410e4f57898612ba789c7dd124d3c263bf86bb0cf93b961478ee18dba0c741364edf895e39e673583aa8dd31ba412e495f8d9e39e24adc1610291201612d880501c9247e0b080d292271afc483c893119520562a68814920b068c77048fd83463b7a47ac1a31e2523be1ab8f088fe706943f948eb85da3b92472c5491f0123762dc8f6a91b3256c4af48d38a923e0a017c2f9005d231e0d28f908b6f16dc7ab48958f8e3e7a43cc1a31eb1074617681d08e871f243a147418f921d0239fc7c90e7d05760d1815c82b7068c0ad4159834605620afc1a302bd1ec63e287b08f671f143d947af8f8a1eba04cc1a70131026e0d3809a8f1b1f1c3c640a1834e028204ec1a701391af63e586bc821f0694087410b834a042a084c1a5021104360d2810c8f1f1f1c3c747938f8e1e4a3c5c7c70f151e463e387908d7f1f2c35f486990f221a2425c8791095208e43c882290d7234c44a482d91a620b2121c86b048521664358858901721ac405480190d620023f5c86b0fd5202646388088fff231c3ff47e9918e1fa2453c8e5114d227e472889e9093239442448bf91fa22fa45cc8fd1171224647e8890918b244c46248679226219a461c91f1185235646e88ee8ffb23743fe48cf91ea23623f2c9070fc9233648288ea8c1b235430648cb919e1832464c8cd0c1921d6465860c90e72324306438390ea0e0a427c8730705090e4278242830b06840c241878342061a04fc1a7013d3e962fa8fa892d717ac4b547cf8f9e3e927d3c7cf1f59047e0d7811e9f2b06bc7d34f89835a3e227bec1a71ef93cce2da8f949e231f2c7994efb8ab23bea762c2f31e2139661798ec4816b06bc05a40af835e02ba056c1af015902ce0d780b282e706ac0b940b1835e02c20b8c1ab02e105d60d58174833b06a40ce41998352066247dc7cb1cb104860d68120823706b408d411d835a04723d5c7cf0f551d3e3e8874e832f)) (q (ReplayFast.packedGroup 6 0x447464c8773063236342f482f70aaa0764009800f045218c429883250dfe12d485886390551447633887b705961b6464c831904d21cd437e8d8d03b208a476083250c3a408a6c6c2cb0db21edc39a86710caa18c264cc2cb1e1509a6189911d068e09a2649cc93193213146c6516b8b8a4272649c4c3098e324a8b4c31104d9459e2f48530a2cb06940d0850701c5458e17a80c90aba04828b0c5c502e9457e80787c2a2bb03e42fa8198a2b714fc2ee860ca2b3016486f5157849a02d28aac55d09e1454e27184e9064d4546217840ca29f0d2c10bc245042d453636a866d0ef9452e2068493081d452633686cf0f2a1dea8a0cfa50aae03b41c3811c8f9f084c31f911b08861a6c3e7869ca27f13141d4888111622bda89ace7d0b36431e31784bea16709b4175826ea14f10c42044b1d8cea4092584c361038a431c7a24b0389261b6c81386db2026429c25e4afd89a23b3a57bc4c509612bce36b858d0a4e0c9c82584ba95cf135428e84b88ffb1ff441b4aada0aa17ac2064aa98ace187430b8b0909522aa42d185a1155a06ac0d48f1f15cd2bbe1f086370cc92b9e57981ab00122b4c0d481430602002c0068ae7227a2bf2576c1ed0cc92ac6313861d088e44d2556cb0315532aa41ff9135155a11d4554c6731552185c58484a90c6a18747ff86310b4a1b4c8594aaf8a123992554caf715520024556d13f154d2aa6584914115ee102c20884a90c46185c2b38533155a00341e7913f07c22abc8758aa8955b450457b8aed00162ac43238aac95632ac401e8ac500160034576caef163a19245764aef8c96191c5774af78816104458481af0356159c7c28af6a283102c8a091478c6244ec31c8633161944e626290b8961b0e4c1ce821922712bde57b90eb16194506584861d0c2e12a436a91410b49451613b91438f0222ca8a0c6d50db242ce0d481ab07260e2c859513f807a2aea556caad007a2b0289ec5070562399289dc6270c3a3f84318863308a141663c084c904f61bba584cb0920b22aea89cc1af0356016a584d13700862b742cd8b08a26f4164581cb03008a2aea89ac1af03560172899cf9104b944c63a2870aa25f1b5c31850598016003482c512d8dae3f8282cc39907260e741c5905915f944ae0ad8185104a2062894c80f1ec5449e31a87450ccd44960ff81b6a2471b4c135512186a60e0a88fc0bb0172206a88ec6dd06261dd2876c49921d9446e10981c4a2330a347805117864a0c4416a5115828617140bb421f8cc619942af82f70de61d3c36c82a28437086c1c8821e8a73090424886c08a6b14e43088534a227125423e51118bf6067274ec6df222609bc74e83650336149488851138dbe0dac862819b222317bc25f510f8aee12c2108c21104160c92886c209041e0c92885c24900bd44262578e6b9cd60ea2883c46f081544163ca8774a20719d47634f939f261c32880c67308ea102a87fc6a703b143f628384aea1f7030c87cc801110943de0f6800511a202bc2518664a1eb07b400281c111a2082433284a3016543ce21b821300bd43c62e187a8a1df07b431c82f70385113e31c844ea1db092404080b0a1d7130c85c47718bda1dc43e14f678abe156c7b350e98bee439e1b687c2a1c7438c20550e58c5217c47b38551064d438e3228f69081a0ed42ac85eb0b7e125419350c98bd24322870c7810ddd417e82f878ea1bf173c0bb50dd8b9605da86dc1c505e6070286cc1f70385435e0049013097a43562a885368fd71fac01250d38b8e0c9a868c2992101433e0e083430385113e0f681c08897113c30d844a8fd71fac44250cd87aa0e9a865c101004d43262a987cc87bf10b41ef8326a18f0bb486050c586d603e4861c5f503394306125833d064942fe26483a8a17b07b433350bb900222d21e3c3c708f942e685a83aaa16f13c473984f2a16b39ac25850b38642050a858c1ab035a033a857c6df09751f3e1a3868b0f9e3da2856c6990d360d1c855c5cd0f4d42a62fa8196a14f1544852c5f1064d428e3db8732a1431b74136509f86ca17bc0a08198a13b0d240b9509b8e560bc284cc551096a14ca84bc52b212b1b5c25d5093908e080a848c0eb0239423e2f9836d0e621f0a82ac42f20a942361a586950f51422e12a80b4a113158c08e50878c9e1a8c31850858f5219c4841cfff0f5542060b580cca0ff04740908f3d09ee13ec29586d70b7e12fa37bc6f7068e18c433887a8a0fb0fb4333507b8b32103283cc443076941ae362906706e21ac2833c6c50d6940d630d86190c1e002c00985370a621b5c81390050b8a172c25e50278b82171c25e500580c2017412680b29fd318640b68fd389b63eae06980cf05ea3a827ccc6c50d353e0e33984350815021e04390349edf021c7c14f05810e3fa2776c08720091f4e04390268b1f021c2c747d1810e3f4a3e6c0871f5518a60438f988743021c776438d810e3c12193c0870c510c9604383a0854f0c941c28326854b0a9c1c782a4810f0e347b7862f0fa61f34359906b0fa2021c0e986629f6f10447db4f7385a228424dcc1291371299e1858a669edf0e340438a5f8ce618c252eca5d14be1d4c52d4f6d87563d7e44188f09e3b3eec258481b90360ea278bc4311e793b7636f84be923b179c1af891c95ff130c76f4a819da61eca4dfc9bf13fe049c54049d78b3a) (ReplayFast.packedGroup 6 0x1ecc49389290fba3d0c243823515061aa452d4153835e25440d489f3033e1a9c3528a5b150608d42f2848710ed05460d6812b12ea079c545854f05d208840d589b3035e25440d489f3033e0e4c30e839d048212440bd82d10f521eac0ab815306660cdc0a8815514ca28f44318019143a06e410c4157835227cc0d5835f0572266a0a9c17f0922090443b838302a6055c3fa88131efa05e4085417f848205fa0bdc2410a9e0ba419c817b02ff060c0c0817d07061fd4409830482f70ce42de84910482153c17488770c1a05fc0bd87f71efa053c3f941e7844204ac0d68975035626cc0d78951035227cc04b86230732067c1c9861d1206079c17282df05c6287453d8a650cb61ca4544899b0922179c1ac87ab0e9e197c168871514fe16f42a6891c86b306b44ba81ab136606a44f9819f0dc61c0437e8a8505a216e42a4905e844304ac0d489f3012e06ac1c9861d0f8a1f1c54b899b05a21d9484141e782560d6448189ad035a25d40d589b3035e25440d489f3012e067c1c9861d073a0e0c4378f630fea204c3a18911108229fc4da8a1d0032234c54289b10f560b4432c85bd112a079c54481b1092219e40508a3d009208824dac12b06b2240c4d689b486b306a44f981ab06be0d644cd872914f5240e0d5812b136606a44f983930c3a0ccc19c8a6512060b424dac1ad12ea06ac4d981af12a2067c1c187430cbe29fa3a1c8130fea15343a149b18dc61bec16885bd0f1d26b60d78951047a090450e865b151126ae0d482e50cbe27423c3c623073206a4494891b0f621c543a786e30df61e1a4d1c6230c2e0e641c587271343457c3a7499d835206ac1a8835713ce24de394899a844b0b9411e801907061c5c3fa822492071bf43d548c18352049c0d7893b065e188c7d182f112c62844371878f122e22a644985388e53188c30b838b0e52457c17847878f1e28423a1c01b091e043c112c14f014104ae09582248e2f006411e9129021d08960d582250ad6272a2b8c7170f6115ae30e839321090ae630b838b0eca3ddc8af4225835206ac4c98355035e24dc4ac877f06620ae44e482e90a9e15ac3bb8225046a09044d186a7138d08963bf877705d21f1c0d581af126e06a44c9819f1e8621b445488e9109a2c2c74289c70d4a1a9c4e189a30bca01b422e864b044915ae0d581a9012e185c1c58b1f0ad61f0c4cd81a90356264c2f387c7035e24dc0cf8571138e09042488f4310ee240c3c487428ae306a40d589930bce1f1c0d78937033e1ecc491892712521f647a18743046a1e244d187dd0d52121c4e1456b8f8e06ac0d78937012e06a40cf87150e8223dc4818ed31e8608d412089a3138e1a9c3d7899a8a2b1b6413787311f410ae63bf895905721ddc04b81ab035e24dc0d489930a2a2a7c00d8019137a197c4ce45158002000c563817915b10ae63bf86230c2e0e641c582b90f861d3c33886cf0ef50ae60d481ab1326256404b81ad0e521c9c4d580fd01b21edc56c40978c2e06a40d5838b035a1d444dc87c305721ca439380fd012e14544ac856b024e27144d580df15a515ae0d481ad01fa279c50480dd15a514560d481ad01fa18741c987510f5227cc5468a8714f6037c56a87810e8a2b5a04bc7510c2e0e2c3e187150c3a0e4c3d481a9033e06b42b585770ae21e144ab83190f8e025c09489a120ea27c42a188c9117e145204bc7c7035206b407e81af033e06ac4c38935135226c406c82df06b2150c28a8ad5118222f43c38f2910da21cc04b810c8f0b06a40d589ac857326e430e83930ea21ea40d481ab05721e144d6c135025e1d5c4cc47858ea2185c1c587c30e2a06bc0d589b70f0a268409489350922121c4da86a513591e163c2895693db06bc0d48939048227d24dbc1a9035627dc09489b6863306a40d58318934306bc0d489390922121c4fa86a513d9255e0d481ab035a255c094895c8f0b15c42b5819f19310c167be814f02150ae63a88617071626e43e187150c3a0e4c3d481a903562974185830506121e1415c88619392049c50742b992b21c540d7819f03561f24174854f0e8223dc47f890310c2224c7a18d8d19323bac09385e50bc205f449b89c3138a0ae411a86af0e622682775c1af035224ec29c8235141a1a9c4ee4d8d835e06a45858127127614e42438a0d0d4a280a585c1af035624dc29c8487138e1a944e147858c3a0e4c3a887a9035206ac4b189cb0f0a2c2a4b1c1270b7a28424acc1a9035606b44b1812712b132663e482e90a9e3bac3a04a5d835e06a40cf81ab035a27cc4a88a8d136625d454587c70b7a0ba42a7874111fe2404449853915121a9454185e5090e1f724dcc61d07261d443d481af0352067c0d581ad13361f143a986ff13e6254454689b312ea179c2de89b9048208f411a8a89143a297432d865d0d522a2c53f8a830a9e006c247806d11960df43ed814f013526e60d589b30c3a0e4c3a887a9151a16f419c81a913e6179c1af81ad12ea06bc4a887c5033e26e47a189291d12326454487171516196453f848f0a9a21da64cc19f1e8623a40d7853912a126e60d489f30bce06b44ba81af12a21f140cf82e505d22874545865b1512124432f86c114fe239c2a687dc8ea706a40d587590eaa3dca37fc1a903561d4c18cc9b913f109a616586d904d61b6416586710f6e09a439a8e8d05ee))) (q (q (ReplayFast.packedGroup 6 0x19dc311839903561d3c184832f014201240288053130227ac34a868722760c6439087250e461b540a8907501fa2b62197c1a9035e24e43118309035a257400c823d05ca18743f887f5101e224447388d30d7e27bc4fa865913d215341ed8f3b021d0c26248848f13ea19644f442258eb221020a7c1e70132053c103c1a9035604cc4c3414f813204dc0f3409d8a9e0ba47b24099835602644d981e7035204c44c9409983ce025c33b81af035213344ac8127127608941af820706f20c244ce878f0a9e02744218963112a245448b880f0fb60cbc087814f00860262197c1e7099a049c0d481af12762564112835f040e0de404b8677061202744b18843112a24643a189fd122e224c00c89d10cba3c44488409d83ce13344ac8127044a0d7c103899d0f1e153c0d481ab06ae266c1a989dd035e24ec19780970cee067c3538911092210944c0869513fe014c2dd854311ce1fd445087dd013a108422b86af1405150e0d781a91e2224ea212c49100a2080c42388e10d7d0d7e0d781a903ce1334093893b012e06ac3e587c712222844345868d13fe018c0298a94844b06bc0d481e7099a049c49d82350482277448886a7035e06a40f384cd024e24ec1208911012e06ac11d89810d1a210c3bb81511629081e0d481e7099a049c1978959033e06ac1c9861d040e180430385430a92153c2a68a09140e1e3c4fe89a31356266c7a187870ea21d4c37d87a6840f06a40f384cd024e256404b86770356081c16f82e905c6279c3c789e30e52266c112884312c61d4c44a891906be177c504872b12062304488435f835e06a40f384cd024e24ec0cf87dd0922240c4884225812e188c1c9861d1f461bf48a687a6840f06bc0d481e7099a049c49d832f12b2025c33b819f0356213c7a1886f0706212444f889312363a1c3a186c3044a1e2c103887712c616ec4df868b06be2442103c1e7099a049c0d481af12760cbc04b86770bfe1afc488820710861e440a886a50d4e3ecc5014207835e06a40f384cd024e24ec1978959012e19dc0d5868d0d1626044ff8051040e3e3488f84248f17067c266832f10de1b0c42788930fb606bc0d481e7024e24ec04b8677035602740288053130226fc347835912211b0e0d781a903ce1334093893b065e025c33b81ab091612444df89110d1e260402890928c2f1b5476044cd83ce06a409289f286bf090424886c28573185c1c588630f8502f60d481ab03ce025c8a4878d017a04a4430899b0bb21f140d789390b6a255c371819f035a1bec37e80d513de277c2a480bb05c60ae205ec1e70f1a255c04b91490dc619dc0d781a9033e06ac0d68935130e21842ed899b0f8a0d7c37d86fd01aa26bc4d285af0a920b8c05e82b9959e15e42bb8acd099a19bc15c88bb116e2a847948875012a043a1afc1a90356261c1af85db06321bfc2d9890f0f151e3604b91490dc6079c33b81a9035604bc09a886113361d642ec835712262664198878d121f2a044874913835206b40d589550df61bf406a898f130a02f45674911835206ac4e381271419240e362809690c71b3483648618c2e0e2c83787c28f1f079c3c78a8a9087079c0d481ab1ee521061ab87b08fab049c4d3478f835206ac430477983ce06a40d58a7b13ca04a44d4475584ee1f5425747178c661b1433047058f6e1df2348c66d0d223f3237bc7c30dc91b9e335856a8dcb19ac36286b28cf31b5c74b456b8db23afa1cec66b1d7d0d7623a8e9286b3090435f433384821244489432b8a9e1de2182c63b20d90b4633782b9886e1032110c0d92255079e0d481ab028e2b720c1c01b14750606172871682f718d43a2866082ab18d43a2866282a70ba42a78f0e82a305443ab8755142505464fd89f2812f06a40d58147012e2b72095c0b702b5025e0d781a90356025c0958151026a04bc4998153132a0904248815502f6266c1ab817f8f66249444986c082f705540d5812b02a204d40d781a9025e24cc0a9899509221f2c0cf83930c3a05ec29c88e70fba16cc2d78999131e1ea43d587651f6105ee0d581a9035a25542a1854f1322268c4cb4155835604ac0a8812f026a06a41c9861d02aa0cc41958999130a1eac0abc7050ded05560a8812b026a04bc0d481ab0bb2266c2eb898d0d5e260c1a981ad12aa17544c889a3132e0ba40d7893302a626542488241033e3a120a9c12b02a204bc09a81a90356054c2ec85d713361a944c641538256054409a812f02aa054c0d481ab0ad6266419885b30f8e06bc49981ad12aa025c3118399033e1f7430688c91232210c79488910f1e1b8c0ab898900360f6c1d1817b132e196c3a7803b153e1edc3bb417b8dc606a40d681ab12aa188c30e82e90dca043c79c898e82af1b8c0aa81a9035615ac4cc81af126606b44aa83990726196432e899712fe0ba43738019047a3e1c4c2810f036202dc1544155835206b40d589550a9a153c4c48659132d054e0a881a9025604d409781ab0ad6266419887c7035e24cc0d68955012e067c3018487091e26344c486a50d5219644cd8983132e0d5c11a82e91da9054609581a903560544096898682a304cc095c1a9035604ac4f981511512054c1af835d13361a9c52d4153835604ac4d981a913e60544544856b05a20ce42de81ad12ea079c545854f05d208840d78951012e067c0a9899b0bce) (ReplayFast.packedGroup 6 0x30b20d6c1ad03560354559486f8c5a18ac358864d0e691fce3db886e8f1f23043c787b710c2159c470862b096222ac43d83ab0822102c2368c3a8f1f23041ca87f30f1e23862618c428f1f1e3c31988e08f1f18ac629878f1895238631588e10ace1034207841108da0eac6338c6b18ca220413b878111aa40c2470c62b096222ac43d83ab0822102c2368c6718d64514632486185a22182460c64b184522ee42b85671106103420883aa912b13f42b848618c5a18ac430840c908310d4193481584ee1e4618585771cd10e5640a8c230c9618b41358ee7058e1e441ca889511751e46316826b058e0afc773831310810e5618082c70c5622ec3c88c7518c631e4236840b20ae103c2088c730ace0eac3c0839510fd22ee315832307220e4c04c8231086a30ec2368793081e1ae43de85a4916f305455a879318312256260879118ea132448f8bda90f32f6c2648c7481330e4419e833f0c561034205809900c521be2cc85ab05a2218621a8b1c90bb412c27848499d423a8c423c557079d210e236905690832aec61d832508da1b2474547f38c561fca40acc230c5a18ac32588150f6e09ac1638c3b08da3a2c35c86c90461205631581af0c9612a4316826b057e205426084c30fe2319c23680d101a63e0c20780071d42058430885a4902b18ac61d846d0feb102c20784110ace42e23f9cc150f1e30723f8c4c3098a2f7a3c9c62b08da149c1e7840b1f06103c24d8af28f2318b4315859b1cfa452c25f8471218a146c776478f88da102c207878d8ace1044875432b834a0caa04ec1a50139054e0d281528303069c0c0478b86c2445a3c3c00d21ad055e0ab90228f0b157483f4779834a20523b8c5d911dd1d4e0d28c988e87120c8ad472b8c862c22394d0f521ed0f7e1ee83de8dff1f243f946fd885e2ab2361c63720f91a560079034883f120420f40558a9e0152349c66f22a11a463208f788d1b0fb457e46878cd6419a311c2ef212118762f490988c0719ac83545af8c7242f22d5c67520f516a636a8e8c8ae31b5485145438dbe4102017c1ad005d13362de889488af16f443c41d186d20742084c63f021110961b5915c86930d248ac437b8c7e446a1bcc37322210dde2aa909a86bf1294845435b8c7a41e21acc2fd21110cce1b38770865f173484643198ac24132184c64507690b7e2e88fa685731044205427d869608ee2e487a8840f1b1433141bf8c860a6c0df420387120e5c16941e78b56183c2d441af8db20b34135419f8a961d020a8c5c30f4d053e12282308213084c0e040bd846e1b0204cc499016602c40308097800e25aa02ac2e90e8101460d481ab012e19dc0f38099017a04bc09a814f1336054402885ff0c06175c4c6805513320cc43c88917112606ac0d781a912661a941ac899480ab06a40d581e7029e266c04c80bd026a04bc04b81af1266042433687630d2218c44c586931302018c02a8aa682130e4c30e810882a30e4c30e87510f0a042643087a680a306a40d581e7029e266c0288099017a04bc0d6813512aa153c0d789330f92025c33b819f02a20ddc1a98983040e04244cc879112321f7424886a71329042604b80510f92079c04c80bd025e04d40d481ad035625542a7815106ee053c4cd82070572212c1bd81af126619dc0cf81091196224c11d898b040609f44c0420380aa080a11dc1090cee06a40d582de840f06a40d583930c3a16cc2d885af1332262c4c786850d223ec43d34151835206ac0f38051013202f409781ad026a25542a781af12661f2404b867702a223a41038981065a08ec15c86090b6616c44cc898b05bf1a2c35f89948573246c33b81a9033e06ac306879102122662103c1ab035e06a4499819f040e1834245849113161a3c4ca4207835206ac15c415180a2079c04c80bd025e06a40d681ab026a255417481af12661f2404b819f040e26040a882b98b6616c44cc8695131505460f381ab0352026405e8135033e01443e4812f035e24cc0d6895505d2081c4c0854f012e19dc0a8899904fb1a341998994840f0cb411d8f4282a301440f38099017a04bc0d481ad035604d44aa82e90a9e06bc49987c9012e19dc0cf83310f223d0c48c824104761f744ca898109161a3c4c5414f80a2079c04c80bd025e06a40d681ab026a2554174854f035e24cc3e480970cee067c3ac85d906ae053c4cc85b306621e4448c891b0fba3d0c24584910476262c4ca868f1301053e05e8357013217643ac805103ce04bc0d481ad035604d44aa82e9035e24cc3e48097033e053c2d8898b0d161a544ca898104820cb476a414f812e079c04c80bd025e04d408483570bb21d6402881a9035a06ac4aa854f0f92067c4398ed30ae104260d581af035224cc245849113161a2c4ca40bd8132079c09681e7040e0262028c09903ce025c33b81af0352067c0d581ad029e04a42da812f127225744fb80510cbe196c4f4830913ea27b42a687cb1e22239c3a187dd05be176449b877880a302640f3814f025206a409789f7035a25740d789390b6a025c33b8399033e06ac1c589cf05ca08f400c80510dc618ec8a482b9017a266c18c87c50dfe0ce43c98a9f122a246c407885d1e86234c1ad89ef0ef21c044ef80b904fa042412c80d7000a0b4a028c1e70132053c09781ad035204a44ae81af1272006411e89f7012e)) (q (ReplayFast.packedGroup 6 0x186c30985a68133310c1ca80dd18220e8c31589a90cee10dc82b82d11ef6160404c8995129e001480281730722085481c494f8c3e126424b84fb14ea3dfc4a749ad842a083419240998b5618ac7bd862d073609ac04c82c3064526a6608862b135a26cc4d1883b135126ce31687f3135326a462049ad8c5a0e6c13582bd13220b0c0eb89a3134e26ac4d68325136318ac36486b50d6611c419987c3160610324d4c995135e10441d5888111aa1bbc4d4878117c526be315840d1ef6160415387a3186e311c600878114cd26b6189809908220eac44088d5135126ae632864718f926a682c8c46934f2f5c3238be093472b143238ac093331eb439a40dd872a004c06e499584ee09ec5e94917a16a0ea20a9c3d51665037606e8c3e82073f2c37740dd872a265406e810302a50b263db873482a718b4319815318ce31846329029110a220442c88b1001e12c425785670aea266c603899102c2052462583011cb9054e319815318de31ec8148881116243f448b41538c5a18cc32382c9001e191c3198153066209dc4c6885711e2096c37682ab0e7a266431687370e6a15444d3433191de2fb44cb83aa82a7191c319891f131a20e442b88f1134609dc72e81b5036e1bb4818825b066208e439e87c905560d440a9896f1352266663e899912e126a631687370e6a155c4d3c5f30a61268e626804718050b264c8826b18fa31c4164902917f6265e44088b121f9040e4ca8103187525c613b84af0eaa22ac418887b036e19ec1d54103801e2674323800f074618b4315810312fe13c42a8855d0ab615644cb89a304ee263441c885711e206d40db825b04ba1bb4818823905560d4419887c90e6e054c4cc8970931b220c733898c934718cc3168bed18a2315428390fd0ae21cdc39988ad115e22ac62b87a305561eb4768890910f61e0407283ab15261d6c20c841b0ada1d4a4cbc62d04d609b406682bd071a07543e3c6c90cd1040e323800f0c5a247c08184fd1336141c1e0899117ca2fb413b8a690f22194c2b88bfc8207003c48f81c70c5612bc45588b5106221ec42c83ab075210441ea840d081617ac0cb8997020609dc3aa825b04ba06d40db89e10f8e0d4419882dd047206840f249978c5a26440028b3682070e8c0028b2a81bb0e544ca83a309ee040c31980dd17b22f5c5ee9029110222c487e800f1799037631980dd18de319c63d84131f5a141c48bc00f17f10376007827b0c6618b44cb8c6118ca2fc42098fbd122e3eb44428851133620044c880c31896037412d499784f6263c3eb8f1b03fe265c4c78801018a053406186471f5a12bc20885bb1156018c43d88cd07521bb41df84890ea629c42e9849908f9040e1ca8995001e040c5eb8bcd0a0e12bc455887b07520f540028b2282070e8c27b810318ce26765fc8507095e22ac43d83a907aa001459a41038c6618b413d810309fa266c4ce899717e22644625891710a2096c15580dd0e6e0d644b7491790f6245c1d5499d98ca141c5fb499b93322fc42848c689333191c2838bfa932f141c5f5410384f618cc1fb862b1f5a12bc5398411115614d420687f910f6233448b871522ce031406183a90dda31945fb853b0b76040c1e987410842227c47f4995932a071c8174995982a262e4c58c1893271edc430498b9316220445884af001e141c5f34991859609aa4c7c8b5110a263625783c10751262e1d483d5000a2c9a4c4c49900bd261e1ea83a893071574066497f8b7e171c206497588260ff24b1c161008e30321cac395188a1924611495798e231dc25788ab10f640a43198c7c92ab255432489568c9f18ac32741ad89822b0c26481ac92b313043168c67098613246318bd70976034425e855701e2163429b4957898218ac499862d156e30c461484c308da30b47c1840f097616344ab49558c5624cc5628c7f18d22554261846d18ee3e0c29089578a320c9a4aac62b12662b14634895188da3e0c20783cf0c9f0f9432783270bda1ac249dc64918d231dc236840f0816159c20889399cf212b2421c62b126630cc55b8c2908da210c7c1840f081610441d5801111022fa4458893909fa14241e78c2d07ca163419349398ace30bc6188ab7095a30b42c68599064e30d43d1851920961e04548493781fe034249ac5e90a6d24ce230842b0815246e07f80268a3b147425d4915898218b463f8c7709922f8425d80d1097a17a42ab80f10a6d244e2298fe3081d20ee2cc85ab1606103a1cac63311820e54608891b107613043168c3b122a30fa41dc91b187a3104209902910fe20ec55d8c3b187e149c489891d808e300248dc91d1886308c61e8c41082640a4442888110b222c4499891b186d24ce02384b1180215cc7708c46923b130426187f118de011c48f8c0a87f7220c73383ab07f612c248dc27711c624660e6825a89f309dc74743e787a20f9c40d81dd166113de27c861909ed245e13d8831119a3c6c33d9030922b149c25d49138c5a12ec25f85bf0ace16441fe8453079e412c1f18326922303fc402490391aa20da477cc4d08263142474cbf308262fda45bcc2b186a30bc2b9878f882643aa1cac3950f1e230447488ef116e240c13b862b187611b4003840b0822243c26084c9035a1e4c61f490f91c60774594490398ce2b0c3c98c7491df2afc6278793189523a655b8c290f26) (q (ReplayFast.packedGroup 6 0xe1c1cb82bd0f163c8c21a83230b3612f443084be93370e441a283430166016a430c55109f51fa63f4883881bb30fc47080dc866307c40ec40dd8c6630ec43082711822003c61f80dd18de31ec5fc89972051037606e833117d6141c4b88c4081bb191c31680dd17ee2fcc5fd9029059609a443f826f17fa242418085731299263616581d881bb191c31690fd131a22ac41c88f110f606d437683a901ba076c39e83d105961cd487f86689317076c0da49598ae6450a430c63310c231d4633800f1339218661d898b12b2271c0078b0d13a221844cd87b71355266e32387b7133631da430c62d0c5640cc430833b0b3e0a841c3831e9337270c4cd897093a30a241418ecd064a07bc4e889dd845207624e8c2cb11d1271e4ac82a5136709a4474495984e2003c002895918e62fdc4a78b3292b330fc62387810dde23c44418e67075243f41ea8b24929f43f41ea8e6a929b1e043af4935836e20d634088cf10690b2631682c89183104447143959cc612ba17fc64b18d106b64608c3a81330e5404c8633035a130431682ff123e21e425d84bd01a60344009894f02d61eac2ab85e9064e18b400785371322271a43cc8e1187d1fc62618c7e8fab319c2618c6285ff004c17f416f82de173c3c5c21920710bfe3f887d5026a0e8c0d684c10c5a12ec25e878b05fe195c323886f98ce13245eb465798fe13245f0434f888e401217fc135098218b425d869512b213043168135097614ac28d85ab097a17a40d68327069e001443c811b18760f544a6847f0e2a1b1c43787270f7e195c0ec89b90cd20bfc11484a3064a059c02e46578cae074c4b68a6d14b229ac11b839e90df18b439a886f0caa194c24c8934929b13f431582ab0e62075c12d8853110e40dc1e2434f898218b409a84bb097a16ac4ac81ad0a3617a4193852b0b4e001461d887902360f541a7862b0d8e1edc43786b3092a12640e9893592da286400c894c869f0aac1608731069e3e7c1c889b303fe273a3c5c62d0736003c13582bd132224d41bb86190aa61e2a4e7c061093e016a48ac36106491fc600987f0908310ac42047f1826a130431684bd0b02166c25d85e90fe206b448a862b0a360c9c4d2c42b0816126402e8985a13a017a4accc5309922f4a48ac9150c8e256243ccb2309922cd23eacc1d09922f3a09ac7f110f104a60948135130a04bc4f14135826a1f52094c9a514ca04a44ef49cb867e05ca4e4c40f229642924e3c62d0c5624cc36385a70f6e3adc73849c58c1e184427d49bd8c36187c27d47738f6e1dca4dac62b033a0de41b786b8935f17bc0cb47c785de04720cac4bb032a12fa3c5c78b03de1f1a3c5c361064a1e2c18989b48d2b001434a49a98c5a06741bc836f0e6a19540ec499586de067249ac62d001e264449a89a881330e540098098929f136c0b680d28fe7092405945ab932a2f7c13a8c52832b16fc27d415398f640a463740dd98fa40a463840998c66310c474809901ba0e5460883a3000a003c7f4894f0c5a054c3f985ab1562065444288810fae23540db81b50dda07fc0ed873d03b21cdc39a85230a36269e47783270946126c02f4195929e1fcc2d583a31562003c31683a907a20654376873d0e6e1cd428d88ef03b207bc0f8802f21021efc19248ef83a61a9c33447f3800a0aac0ea85ab11de1bb439e8c37137a0eac1d4841107a219a47cf88d103fe017a2d5c277186d054e6088005001e3fa44a7862d0c5616ac3f98277161a054c44088d50dda1cf439b85230a3624cc19347f3874618b43158c4b157e314459589330fe60ea462b88810f022354375873d0e6e148c4d1c51b064d16ae002894f055630dc13b89bd02a709dc1d583a9082216ac61d89af02a5253e316899111d330ec06cc64718890266621863301320e5406e8c110746003c002894f132a03644d389ab1386065437786ed11d21c746388b3717f640a408090fa92df200406148e984b63e7c42b867b205506564788883187a40a462040d9832a0e8c4a78995000a23a400283a30c5a1cdc06c86950822111c47181db137123a64ca873d11d21bb206cc005001e18b439b80d90a36046a474c8f111060ea461d83d516510366002800f074618b439b87350a361a541bc84fb14de25bc4f08a6301b223a20cac3a3129e265415581d703aa23bc376873d032a18ac2b889c50f6e148c363847d0d7106561d1894f132a0aac47786ed0e7a07540eb82c1059e1c5431689c50d8e1b240ca9027088d06560eb8005001e268c5588194938b18ac35a86b30cd21ef48894195832a059c19249a38c56017480288d109321ad24a7c005001e18b41cd826b057a26444d4836103aa268c4e3894f1dc20c4c2c1832502e627124e3d027088e187c24d849d2005253e1b0894f07220c8c09f89c580c2093402e49c39896191c62a49bf836a2af441b49bd9f8e22124dcc6c7093619a2477c8f111e6220c42c88ee936718b4315834d071a1dd21a7c62d0c561eac7588774832b065415589950c5a0a9c4dc84bd097e01442a8832509f617242e589b3069d26e64da85ad0c1e186430d85bf023a11f453784bb12de27845388377090217943a98a76936f170c3d149b393662f42477c3ab04b623ba4dac5a70c2217a483449b383fe3ebc61b49a99dba12f42a884fb0c1e14da4a7c78b071a0c9419e80630166) (ReplayFast.packedGroup 6 0x12c2453cebb1f1d1166453845894130c2c6fd4a07826612ca501c6351b5927fe31a8df693fb18cc71449fb898e12c24fbc365033127d631a8ddc93e7141c57f49f18c9633ca4f7c611033927b649d825e93d718e431a8cec93d31f6402a49e58c6a383a4f1c6331c0d27863198dfe93bb18d46bf49d1885a2c724e5c4c321f9271e1008f1a93871fe44284997898a265a4d8ce5f04b926ae26390fc933b36ac1008ba6932f130c6584989898a263a4b8c64b1a61258e2cf840e92af09d40da49558efe24d219bc33702b92546158825e92773fbc42941f783ee0a4c0de49178f0240c2489c0ff01c9243e48983c4921b130c4b848b78986245a43cc8ad1cca3b44073c13101cd210e262827511c51e2e13d84c70f151ff613c80c28fe3216448647939f7641c23c5c0c30ffa41c233fc3d5217d19ee1ea84c30a51195e1ea84c50a53265c1d444a7a176030a222c27b0992030c87c83aa87cf19fc43f412d825a03121e5c55109e50e6630786190a61037602d805f0b9e05ca04cc0dd002602620b6c445064d054e2f590528133037404c863302da18b40a984c10976149c2948399000e0f2a1e6c161019d0f2e31684c109760b2461186490cae31c44b180ce873318b425d85190a4214a425e862b0b02001c16481cb072606ac1cc80cf0551072e420832708be102a0a9c16d07960f34138800707ce1924253852703961fc41e7841113861e2c1cb81530551129e6388b3718fa104c0ee88e287cf05b400383cb079a09c46178c2b08261fc21e6c2710c5a303c60e8649183e149c25d84bf0b7e408c4f043cb82da09c41e580070c5611b420584110fe10f2e6078ab50c921e4c60f41cb87a21fc440d8c2307ce07742098b3282df31bc2618c6c82db09c431683cb000e266c0b6839705e60bdc1758219094e1cdc02f83cd08221fc4608416d82de001c4878c11108621e40a9c38904e222dc3f8841113ba279c49d86690e7a054c0db81b503fe0184065816d2046308c0e581dd14c219ec5994153907220dc44188d50dda054a49dc3c913c5210e0b783a30796001c4878c1113360a845868219064a07f4437816d1086194c1e7878b0926111a3c5c21913121e2a487cb0d079618ac4998950916f09c40ed88c113c9210e00382710c5a129c02f8411116e1cdc42148b784e20b1c421c3cd0fe3243c61144a791a202cc1f18668879b267432487f082df0e8c1e582710c5a13dc09a82a5138e0e5c1c7839905ea0bdc175821904de1cdc1e6816f1e4222dc3248c7d18fe26c464143cd8432001c1e6862b002221bc09f840f081a3b642b288ee879b08640b743cb8746210c4ab8011000e0f341e589c3059224ec0b68161094e0e5c17982f7043219a4468895500bd24ee067904b09e21cc630d85c72009129e4ab89c30542210c008800705920f341d18ab109fa18b431584a709822674067864902da24ec28f852d064e1b1c35a86b11d161cc41b88f24894f255c4e188430022001c1e583cd07462ac427e89ab0822272c4e8832513ca279c33485550e9e14b425380ab064e05b480244a780ba129c0b6832693cf093c12a805e93cb3b14128805e93c718ac75449dd829e442a4e8c62b06c6273e1b386b893970a84316862b04de0ddc4e5838905b21cc436486b0939708640fe878b00be129433449578746210c55884fd0c5a04d415289cb139e0aa41cb82f305ee0bac10c8f21116e19244ab893b0752147c29683d10cd21b1c193800702d221ba4e7c345067609bc862814293970a9431689c7072e0e3c175821904de05be003886f1396186c0b749c78552270e003899a908713f41dd862b161a0f34207840b0bd2210a4d9c41108da102a4d5c3ab12af220445884af187d255624e84469277255c3f8c7f118ed22de61888b71859210e420851f12aa18ac49d8842934f103c20585e90b8216924cecc31098630b2477c46b108121be02d8fd500c1189e1a18218835b0a841a280ce81bb02640d6863301b90b2617a89aa81bb21bc06e8005133618b431384c109761a54586800f097a17a4315899d134e0a841c381f105ea0bdc17580cf03b205842d3831f059240cc29b855311dd269e14189a702c2033c4d5c5571d41269e2f485a71d9a0c94315826904521b2429b86b50c3e11f2437c0dd0c5a189c26084bb097a21bc4d386470cad269e15285e90c5a146c1658f2306760aa41cb839903e20bdc10c81d90e6a1a544d346278c6630ec62189d10c8e26741d180dd04e2003c0028fe91336408c4f0862713560a8417b82eb139e0b2447449ab800a266c13882831366271c4d58b3305960f54791881b1386076c4ee83248c4f189c0d5834e93c318b43158c171836307c20983ab1102011c46a8bff0dde1e0461087b71f69277e19d8f2293a30a944d98271133a273e62089c7988e26c63c086ef187a23c4441902893370d141a189cf133526a67af9058934b22043c088d50ddd267606e899d000a18b43158b0d1266266c4d282a1072e1e2c10c80b300b6032c25d84bd0bd2210428d88e8934b0014315893313360a0c315883b001e269479189c306460c942cd8e7d02c205141148471135226c24e1c62b045a0d9c0ec86510d65269631582c303ae0b2c19286c90d6a1acc23887c2933b03741d1862d0c562c34002883b133a186c8a5859b13492676152899b0552))))) (q (q (q (ReplayFast.packedGroup 6 0xac4073447988f2141c4e588ad116a010c768885901ce0ac4541c0011845039e073825e94c7192c6d6447980020e560218c4285b7010c53141318262004c021813102df002c61d413182de11e41ca8a8302620b6c404c0471b4d0b6e56081310a120ad456f8db082631424404885705b604c409b8eac958319d47ff47d580862cda1cac16f08f237e428482b515be403c6fd416f8faa0e540b78479008e2b045818ba49583130c33a8a830a122b042578edf008622b42088ed1220e04c46114ba5808e380a541c00d00863112113c4c3044d28ee3248da48fab0e5426184791bf2142456084af115a3694768813182623fe21cac479072a00343ea80430c9230c23eac04318fd0e5623c8e490c9237120b7c7d5095211e412c86e1072a28ec2618047150618e4318867302de3812541ca83158236021cac479147620541ca8e18947711e470a8509056a2b7c70b47d59476011c3ea4a3b88f212a412c86e114762e9431c8a5e974b035c5e98d988fab1f547224a3b9bf620546fb4a1183fe24d245dcea10c3205d223cc04708f222ec5088a3b0c2a18e431a803f174a003402180989477185431a81b1001a00fc0218a3a942311e46f888bb917629640068a1097bf310c55dc03d177528460218a10943b28741694a598a3e1d242b84a1d85da19a2508c6751576284401f8b80917719d47ff88ba933311c474948bba20618e43db86d51bee130c6fb8d770cea09dc45d83010efa1dd42b3877f116523860218c3a917709dc73488bb1cb913e645a88851419089e11384f888f311e4470496383f63c02470cdfb001a010c623475d88da12c42b38e9288f311e431986350c721d7400988e08ebb0c2c2bb8a59143a443c26189fe88f30c2c2bb847912c62f7c3a286cd061615dc8878791115e22d4138890910b222dc12f877f055626643ae4bdf89822f7a4b1c7d5002605be2548963001a010c0b749638616443c02188b510b2097c15889628fab0c2c7208be90986443c3c888b504e2216412f8f01056207b46e044798ce62a3c3ea8013001a2f842618479056236b223cc46d0ce60c2c56f825f09fa215c1e7888307a211e42054be18616443c02188b510b2097c1588c2291c300345f0804311c12f86185910f008622d442c825f0562303c40a8c308fab12a45f08a5903da002c5f680430fa92fb63c882711e012f86185857717c22fb45fc8a1d81ae22bc45a890910b2097c1588a1d129a37125f6cbed0616443c3c888b504e221641bd825f056200fc5d54be186162f84158825f10ae399c5fcd10f17db130c6fb4be99b2220547204a598016296440a804318292f866b788151b892f7e3668ab317ba09c43bf825d155f1fc43af4a598086319a507c00d1bed258e0068c2a92771e4413881c29217004c6bb48b78d9a44c2450c6471bbd14162829108913b191c70148798c8e360242fc64b1ad5216e207876f0d611a763bf81ff0d39213633a8a58909719d44b148458a0e0ad440b8137026624ec16d48178a0e21e425947618c92390a22bc6f10d3110860d181a501810f4e2a88736866b070c0e281eb221909fe6f8824380822eca102c5730409089e5078856840b42d481441e38c8e38620bec673151d04e618585770a0e12cc45a885904ba00fc4578909102e2b7c15782ad155e1d843af833503c609fc42d885f1da6208422b813902fa3a220f1c5770a0e12cc457890906161d7c3c1894d116a216412e83350ec21f144568ed122ca2b7c15782ad227a22dc4f98047008619ec1e9803f0842227445188a1109a21143fb884b1e86239c11381e30136081435e8242906f242c41b4bdd8d9a1d143844a1d943a3462540c85512160974540875e97a7365c7df82b515bd2abe15a8aae970f19ac34e4b859a5e19246934b7f842639ca092c12501812cd612880b29657226c2574b258ae62bda58fc6c50cc9281e3248e0a923324644ab48098a1220247338a06872b142426183951ff92c7615a85091e952c36262840b081e10442b38b0c962b00f45cc4b0d9cf22bda585cfd71a092c2608080e4960719246d34acd8d9a2b3257ec5c30d2d2bce39686b0902b130c40a48b78aee22da2bac5751b912b7613c879095b3076c4ab4ad78c92377a56ac27b22852b4e3388e6e959f0ac415a8dce959b1d14559870b0b9213ca503ca071ff12b1e70286cf1c0125561388954958b171c2e590049587186c309849b0b4a1022560c509072a0b6a55fc04518452af6022804116fd2ade3668ab2956b159c208840895671d143874ab182d24012556c101011e24c2553c6491c592a863248e02953f1b3454bc7450e6509f63a281c50e1e09f43854a9590820c9c2c48408952719d47524a918386433c1514a8b84f24382544c5cd08a12a1e0228c3e950b19d45084a818efe2a02541c30b1b052a06138871094ff18cc6fa4a7b84f2365253bc6330c7233aa53ac33b054529ce309844682db10f40b64a5d94ba358a538c4c9195929b62648a6b8202030a534c0471bad279631989e494cf011c6ff447988220e9a233c47908ce0c9a532c59f05a1298e04c8b8694c30e2410c4a5d808e352252dc14d018929662cf840c947702645c24a1d8562370a222c101088928661f383aa94270d2c3ba4a1191de164c2c381ca91df103c477840c86d30da41184a0f9106399c506c3ab1f6e) (ReplayFast.packedGroup 6 0x7d469e4e6b9b9a047272fce5f1e0139967818e5fa18207124efc2cb13be2aca2c1c7a50f56160c2e48c749c9314dc0ca4e2983aa06f26e8c7a521e213643d44dcf85ea314a6e6c5570aba12ea2bcc55d0af1264636c89909b93094405a4dc78c723cda6e2c5510b920c9a6e1c5e30f8a090476b4dc18e6e1f0a6ccc4f3202a13d2189c313214136561fc85b10aff21d4462857e88bb0ef422e4d9184921ada6c6c3f90afd31360008c4c9ae319140e04d6f800606726b1c6330ccd31362528c4c9aab07cc0e04d498496413a69ec24d038134de2e584f49a5f001457280070c962bea696c507000e2bea693c26118ea032c0a44d19868a05da676c34521b9136626c8c3281e70bbc079491585d62452675c1ed1e892b762638adc99470afc141826a9943033406885cb02e9326e369826c81e7155c0794c9984e229aa641c63707d2199263dc5bf0bda0c9a0f7c22903de07622bcc0c9023915de4308c748aeb15d46e88d390af2371a2bac5750aee15cc69b45758aea34f263ac6df0979306e4bf8c1a98db17041ff85a698d70a0415f8c5298cf425c29582cd035e000c8b180fc98cb1b64165873a98c331846dc8dbd098e327a630cc6119463282630c4c9098a373262bc14318ab0dac1374c538dbe09aa2e8c5d102e931462e58172989b0954058472b8da60a3c135872b04d930d636884bb0c822f82619c6d10979074e3a286cd03ae074c39a86a702a930c60f68f00985b07b435181d89857017424c807b200930a60a681428f4f18cc362869b0d2e0d2c2e487a6984318dc30a4c1b8aa227223b9c6710ee5305e2df85510bd20c9a540c30b15012f865f083b6981f0aac7a44c0b9fa21c3a601c36506412ffe190836502892fe61818da497db05840a24be9a19210b4314840e97c30ee486484bc97bb130c8844bd38196018258bc3b7076a15448694a8388620ed2538c4c314e1072e58b846d081e2aa43fa84c309822c34006864901ca2a0c0218c3703962f264e68c7e950711b454181cb174b38544e6c6351399072e236840f1f0624cc36c86310c9e0f3c28f852d03952a0e5418f771bbd2a0e6aa8cbd101605845414b178c922c5c006864908da1fd4261803d188a2e167bb8c42962f2ef42368f770fea130c5dd4adf8c721852531c4c309f10ae614e8f4481cb192c33980e4844f02140a540e5844e19240728df914c618e488184c31bf60ae43aec4750fe90ae631c82b101ae071c61d801503f60704780827104b600f44288bb3119a084c37787811be9039623680e509861d74455887b05720eaa072c2270c72039c23686490c622b7c207840b161a159c554859508222c5c07284fd13da0f3a58bccb1151e32ca56fcd4d0d9a352a561c16110dd089e0e3864b044d0266024809894cf1254561421f8c5a087a3c3c6db0f0d29765338a5c907719d441d47298c721ca245bc635116d2b0631a8bdc95671b5c4c8491d808a24724c5c4850179081e31982068dfb19bc37e49338ce624ca4c1c2f303f923be4c58666844f089c6bb867308da102c208840f0ace2aa48758b0d0816103c073864911de16544c14a83908e033a4c1c4110ace0e8c4f683cf09fa039476f8c931eee326a477cd2d1eee2e1241fc1611306247a405c80b0b2a23ba113c227150619cc15881dd137e09d413b827108da103c205856708222aa4559883f1582130473c875c9567220c73383a7156612ca560c5c1039e192411186b50d7212742f68327108e034455accb11eee32ca423c561108d2ace27e83d1079d2a0e113801701ae005433982b103ba26fc13a827708ea103c20585670822298c5418ca8844f089c6d28007169d089e1138d77000e2d2a113c0e7044e001c2368673081e102c586856708222acc27e83cf15522d042ca89ec9567039459d4a838a120392113c673044e205e0008b58844f089c61d88170a12298e6fc8f771bed205e01e881693db0f943e640e589663b7c45a84c101c924ee0b08142926f0bd415049118c922f22405c8ef0b12072a072c2b110162164072893704b5205e15880e7102e130426282b11a862ecc6548161123e033c1388910908b167c4ad481789f2442476f880b10b21224072825b05c609d43bc48158d9e19b48324479808e37c216dc043184504de3238b6282633a8406840e7826e04c442280e7008604e60058c44826f011c07381370086002c61e413781ce04c409b8639000a07b488182db026604e216dc4c30cf624ec5b2413983622d8432b81391c2d04de07381310a0e04dc31a863308f20b6c33d8b5f121a2d2a16dc03f00160b6a09bc0e70262440c23c8133026e0e566bf867b169504de1ca867b102a04da1cac00b072904de3258507139622d46c1827716262c5c09b4479800a039a181c6471b5d0ab63238d7081cf039c098864b108a36ba099c6731eed039e09880470266369c098813308f21b3431a850707760e8c1568b4f07aa195c64e852909822acc138829d1ad6039c44688b5110a0f1425983a708a62ad2073c7450d9a18d440587d710b206d407381db055605543338737055f12842a983f4855b04c40998043150504de40587d710b206d40db80e704ba08e415682af06060792099c5070562205c09b813313d911e6098850708f2298c4e5867b115a22d45608b4e926f09c449b447988f204c2560ced110b2)) (q (ReplayFast.packedGroup 6 0x6942a787dc986b305c2df84b5093a102c2d04b1f8e4e3f924d0c7270aaa17cc4d0477989221de2564cd771bea08045d94a7189263bba086c0db0219295e36b8523097d29566ed86d31c1d293e19d83630649291e36c906c948b1b147ad4a43a0aa18f434983a11e9129062688326947f18ac7f34a3d88160e842064a218ce6276e21889dc93b313442b08dcd0c5a0eda4e9c4dd186926063198b1e9293157c24a8326928f12d4388494587c60c9a4a1ce5f076d1196232832692833d1c0db493f9926362c6ce84c9192d24065388de7098e329a47ac9971bd5213e66882751c55204e44f884e8bc3175c2408d948a170e441cb829e86ff02cc1bf807f0102274a1bfc9d900fa2882171c2372241060e29d86110c3e069427e8183017202ec5188a25145a289c51985d5025e156c3e5860d119228d44118f290fb22244174815d033e01244a0810d0a1e0f620c1c53b0c3e142c1718017030629544a387cb016602d402489050bc217744ed807f149d060e00b853b0c3e06942ea837f11ea18340248823016a3ccc0c1893e86ff03fc3e58a3f14ae04bc2ad80d502922b22171c53b034a204c2ea82e30c1a1f2c1bf8a3f025e2032171c8231e523ccc08782e31449204e29d8611034a28f45188a4314aa0b8c3e5880d021e048c09388111e5226043ed87430336293c032807f128a1de6120809e8a1714ec0d287c905d2250c0878813101e240446485d51486067c285877892871f2439e84fd0a76184430f80171282012448288f50bc217744ed8947149e01fc0594941834a005c05a89431282251c2da85d512921f2443a8e87148202e4513801b1279290637f80d701b6056c091819913012526523801b1291251e521801b128925064a38a45092225024a3c01b091a251a4a1ca410036250a7dfc391072e0a8a7ddc2f502313ede26f83fe9f6b16747908d271dc1119e2f585bf09a2119c19383a11fe93c56633852b1e16050476e4f05828a0cfc1904ead8bde17d476e47058daa19c43824ea9892639961f483b49cab17c41da8493162d054e25d8153097d26ce31b83b5087626ca6bece550c92372a5f0ce0b0c9236a2395c8791aed15c606680cf04e213047a543ff97c212ea1e4c62d0c563f846ba86331afa0f2420884131af215c46bb864b07fe35ac6bd800f1f6a338a2b8c57107910146028872a97c301445f04b1780a22c5a72fc0511d5137160288dc49b0701447564c1b80a2306a4e4c051139130d60288c3498f7014463d4c1780a2305a48ac051122935fe0288e6497d301445f44b4b80a2397a4f6c05113d9202e028880a866b014419a416d80a205b254ac0511529119e0288466950b0144542483b80a220ea420c0511081193e028864e935b01444d64a1580a2454a505c051221908460288210940b01448604a0180a243921efc05107bd277602890e2810f014404349b380a23c123e9c0510fa5163e028858e8fa301443e847cd80a21f32314c0510c510e8602883a09133014478a432780a20c9a192c051064915c6316862b1fc235d43198d7d082626cc6bc43c98c5a18ac7f08d7513ba35e41e485711aed0f262b38899079235ea4eec567113235ec4ee8d7707930f246c08649002635aa4eec8991af618ac1ff49b59ad6268e3258d76913318b43158fe11aea43ac4ee45718ace15c422a8c110016217a2b8c6331afa104c1fe889910f643345a5864b0a1b00146b543c98dae149c25f85270dae12ec2df8011000e338c5a583c90a1a1344269904b1b9a13542ad8d751afe324408086331afa11b42b88d79088e360c3d184130f0225e21e4c62b079211941e743c9801a30441e4849b081625960228d788a1b01442df832718f617ac3998653079d0ffe3258d6b07fe10660078ce287ff192c6b583ff08a639f40058d29008630421ffc05101ae192c3238d810dae0e746be86311eee35fc6b58419204e20ec6c187a30f02106c1ff858d0b36002c4da8d29182205e4502441b80a21b5c207914b097e11c44d1441980a23dec6949101182205e406b86471b021b5c1ce8d7d1eee35fc7f08d75081a102c41d85810b1a26bc2308d83136e0c9c3c087490a3637345008a151416259420c841b0a1a1d4a7dac40b08a610342b385070966192c4568d6b110e0f141ea800516953ebe0288fb31f5e39ea7d9c42708153ebe60b840e9e170b347854fad80ae455a7d3cd710c720c2434786649f4719045474fa18a4e40ea7cfc6d91fc13e36217866f0d2d3e1e36b8a5e9f0719cc73b4f7f8d8a1a627bcc6db1d813dce2b991389e771b7c27082910e212aa672c803a90371b6476f43938ce6102a1c5cf3b09610c7e1e8881a83571e0449a405180a244da0d4c6391d2901465548051035206ac1c9838b063e051419186dd0cea451c206431f955201440d481ab07260e2c0a2831e9ecb19cc7f04f63896a03f27a4c42f1f393cee2b381449e730f847674f378e6a3c9634f86609daf1b5476b4f118b420512787c1ed03b13bae23e86b49dbf19ac8304ed78cda418276ac2710982238a3b9c6d50ee53afe00f89309d7712dc3184eb78226139c0674ead9d523f2482483269d531394275832685770aec3a04ea586ce0c8a74bc5c709e93a3e0f582811ce339c40e14e8d8c6e199a72fc6391cbd39c6316826a98ab1b7c1b28c549cdf1fe45354d3d8c72) (ReplayFast.packedGroup 6 0x1d9c6364089903a2084743880f070621d446383530bba275450f8089145500de2b089670032285c240815f103e1f6c7be865d146500d61a6834b068e267c0d18341144a0ca41c88385006a259c11086110a76157c2a98481146a28bc3e482e9006e005c05a80b30092057c40e8821101e231c4ea807d143e0d4c1718383146608cc32e8a16806f0ba43e4880d1e9a048c0938049017e275405a807d033200dc50f80d7142e0d4c119809c8917049c09789d50bde28c2110c391044202d40008f948633230c2be4221805a00e419385d3068e0d2c01a8967069a267c1a08a25071e0ca41c88385016600240058077001a018477489d51df6288c093835501760882094c5d3144a17d42f489d50252066e1aa8186806b0e3c1c880351d4600240594039869a0d2c1a3899f068228941c78329072218642e6879b0b92170c5148a31025e037c40e881f1d0e203c3ed8039033600d418c419b933e28b44b3819b00c202d20cdc017006e234c50b4039933e28a40cd8a25146204bc51681a300c624f4029848b007203544b38b8917262a8c2a488750ada15bc5c88b8f090b19cc7bd403980720c6606981208073005c01c80a1047a285a0cdc0b70176048418c8017006a285c49e8053091608f405040df82ba056c02980b7017624f401a8120812304341a583470312037c5158341144a0d541a6899f024e068c1948827105a3a1c493815d02b631340cd8a2709020c9c2e685c9145228b40298091127912062ac85610175066e194810d06960d041a38a25069a267c09388271d0e057402487df0312037c51587c903460e442a5860d091e1224246893d145228cc05885cd0d1611d4226410d86960d1c0c480df14560d045128355069a267c09383910b5a181c2dc85b5145a28c42f58c17064e28bc2ae855912ce289c06d82e9030a20a4407810d002e006c49e807b016506261a58341068e28941aa834d133e049c0c485bb1452127c24e8493127a28cc515806d030e22a4415418988fe0d2c1a08347144a0d344cf81270f92068c1c7832902b2062441388251d0e21cc0ad854b0a82153c05b8a27145e259c24d8f89033628a20c4c47f0c3628941aa81270f92068c0c381891d0e21d42a58541144e28bc31484a3145601b449e4189944a0d540938187065200f40ae4159944a049c3e481a3065228b42a388750c1a3a1c3ef815b016e01ac05d40df86960d041a38a2506aa0d344cf81270f92068c194839102b228bc06f818910323a1c7698825030e0194036893d0166005c2408a2d0a8e237443a8967090600d4513448186960d041a38a2506aa305c6e28a310be628e41acc7590f65037e1a3834b02b228bc1a6899f0b72037c2a88a2c83130d1c1a58159145e0d045128355069a267c09387c903460e3c194815b016e0d6451680bb0a8e3e2403580d70122062449e4359868e0d2c0ac8a2f068228941aa834d133e049c3e4838f0652172460b85511b8a28c42f98a3906b2153c4b38f8901ae1494475435986960d041a38a250eb20d541a6899f024e0ca41c889690f6505661a58341068e28941aa834d133e049c3e481a3071e0ca41c8854102b2209c41287df1d0e145c0ae874310e601245138487090a120449e8a33145202d41ac868b0b9a20ba28bc39106520e3c1a3834b069a267c1a08a25024e0d540ac8829117e15041c285b90b6a28b451880df0c2215742ac8967144e036c1de85170e2a1c6451c87670f85037e1a58347069a267c2da8a310b5a037c19341598a821f240d18187030a019403680d701b624f44b380b10166012400b8035144e120c1de83d9111e1c4c74388cb02b216e405b8c49145925a60d18921124e3a1c41687dd02ba061c243804900ca25a206fc34b06820d1c5128355069a267c0938329072217a42f68a2f14721c643da8921124e3a1c4168187030a019403680d701be036c49e8a2312ce02c43e38049016e0562626c5d30bee17ac2f88a39146228bc3ac87190f6123ae0c288271d0e20943e481a32256057405b84f311d621cc2a5854f144e259c1d68121145200d4029893c91d7120c2408a27075a28a243bc6fb0e9d066e06b834b06820d1c5128355030a209c74387df104a187c23f861b069a267c0d183290b7644ac0ae80b700a624f425284a3093228cc5138a2b0f961d0c4398a2f0a96153451a89670df6325c29584f4817f049c09789d5146217bc0cd40918652209c743815d00921f7c412834b068e02fc26080bb016e0e3c1c88091024200d4513854510da18343e58c4d146521b61a5834708fe12242468a2914660d662e6868b1ff61142048c61f0ac615842ab80b5146a289c51780330f92285c3a182e7145621b48768233143d01ae5128355024e06841c78329072206140c380d700ca047408c83591f12187c29d8561146a28bc51387c901be288c035893d006602c450b804905ce057440e882110461f641c187430e8208cc5158719143e1abc51c406b8f9228941aa812703420ca4035848f143e21d4743815d012221dc17388eb142d3bbe24488751d0e0574024805312d302c449e40bb92d2259c05d8a2c92d302fc05c896883130684243806d0bca0622707c2fd0ac63a826cec365033900c60188ea29b2b03a41bc4d8b8b8e126c1934cd1893e3eb264bc56305fa1d3a38fc71f0f6111762ee845c9927))) (q (q (ReplayFast.packedGroup 6 0x12e2e187670f8605ec3d14033945a151424681a3025e175c3ee860d11ce208c47d85391e66057450b893d017601240198dc8807300dc036834b068e00d4513834d133e068c1a08a25071e0e1401c8a350a96012c51c869f0d4e1a9450f8a2b090601fc048806f145e024c51885d702b218344ea88231e6602dc05d809f81da3e22049c5c30ece1f0c7bb87a280df120c1de85dd119221cc44888a507b2117400b806500de02fa048c34b068e28b45158a27070a1e6434586890f8628a41d88631074a1cb451783cf077a378a03fc34b068e00d4513804b147200dc01c8a3500da17246e28327145e15744b382e90b920d341a58347133e068c1a08a2506521a7c35386a50d0e3ec450f8a2b0f460d4c3a187631e8618c41198651142d012e1a58347007228d401b8341144a0d5c0498327009637142ae8a2f12ce177c38c8e891fd60152025c34b068e01fc514868b006e024c193804b068228941ab8035144e00e451a854b071e0e140488a2f0aca177c38c8e8912461f643a0873f05c20b9c3718a23142e1e8c3288e9501de0b52048c34b068e28b43458341144a0d5c1a6899f071e0ca41c2855712ce02ec04f871b144602c44ea81270bce024446e8187002e006c03280bf91a224f2058d0c501f2002c16c409f86ae015447b88f91da63a1c3da8f3302be28ac518804914e101fe01b8093064e012c1a58347007228d401a8a27069a267c1948411013e179c2f185df13aa28ac5178dc50aae28b44b380bb01aa0e9403f8a230e36331431b83b080ff4314212807f024624f400d88dc813f0d2c1a38035144e122401b8093064e0d045128357007228d42a5806d069a267c0d183290c1a21cc4118ed31d121c6438d8a2f144637142ab8159017627540ad81230849027624481a3025e1d642f085d91dde28ac306806510461f7c0cd815d13aa014c03f893c81270d2c1a08347144a0d5c01a8a27007228d42a5803700da0d344cf81a30b9a170c5148a3109121d642ec8fdc80970d2c1a38035144e00e451a854b006e0d344cf81a30682289438a804b064e17342e485c30125012e3d68039006e00d41a3804b0c6a2adc3668dc50e65012e30c871506960d041a38a2506ae1eb451a87170f461d4477187af0aae248c4f489668073193401b806d06960d1c01a8a270cb6285c01c8a39013a18c434186a10ce228ac04f804b0f421d34193409f8bc60d2c1a08347144a0d5c01b834d133e1c543a487450f6a0c9c4db89210b9a28c44628a29025e1d646c6409d86960d1c01b80391472196c50b806d006a289c1a6899f03460d0451286f100961c543a48723064e28bc2e685c90b8614fc049ca29145a28c4244877080970d2c1a08347144a0d5c1a6899f03460e3c1948fe50e9e325c517853b0ab6259c05d85df145a007c172818111ca043c49e8049101e0d7c43688c8807319341c2804b007101b61a3834b070a1f2c3e287c9146628e451a80390c9a012e3a487c30ec61d943184039870a0c9c3cd87c30d3e1c843268630806f0d1c1a58341144a0d344cf848b0c22174c3078035144e068c1948037127a00e44ea8355009624a403680930c1a120c51588990bd628e41ac8a3081270d1c1a58341144a0d344cf848b0c22183c51387c5147222642f685f31456051c51783bd079e2b82036c6110ba60d2c1a08347144a0e3c2a2854b0a7e28b451a8a2f10ee17a42f98715146228e43ac87b080970ca41c888230fbe05740cd804900ca02c201cc48b034617bc2fd85f90bea28c451c8a2b145e1d643e283570e8621a41874037868e0d2c1a08a25069a267c24585d3006a289c0d1838f0652123c01b803912ce153402589d50bf617e42fa8a39145628bc3e283bd119222441ec404b8c22174c3078355009601b451588990be228e451787c501b641ca025c187105620943ed88730702027a01cc329069a0d2c1a3899f068228942458035144e00e40ad80b7071e00dc24785d30346024c4ea806b009620ac04887db146a1de404f8a33047a196c50b40938c22174c2f785fb0bea188c5188a39145e288c3ac87c506ae14fc789871e8097123c30885d30c1e068c036806b1456209444c85f1147228bc3e2853f10e500e62478a25133e18442e9860f0346206441180931da602744ea806d145622642f88a39145e1f1429f860c806f28944cf848b0c22174c00b801b12ce3a8409080d7016e056c40c8ed3104a02744ea8355030900d6194834706960d04512834d133e00e401a893d006e0c9c24580bf0096057205fca25133e0c9c24585d310323b4c41288c3012602744ea835500da06145158629113217ac5178a3914621d643d885090af902762e985ef0bf628c451c835706b1024e40c88c3104a3b4c4118a25133e122c2e981a3025228bc0cd89d50bde17ec2fc8a31147228ac3e283570eb21ec4243857d0a02183201bc347069600d449e8039069a267c1a08a2506520e14308853b0abe154c2b08481146a28bc4b382e90126019401b8f4d021e0124029881114521f6c3bc8a330d160fb422840938112056c40e880f0216231c06b819d13a9022609180be806f0d1c1a5856112ce157c51a82e90f92154c517834d133e120429d861103460d045128329070a019401b805301260254514808902b63ccc0918127146227540cc80d70dfe17742ef8a2b1472) (ReplayFast.packedGroup 6 0x289c029824102ba2bac40f80650fb63e94050801b12cd00e61a5834714520d04512834d133e00dc518812f0b6a1f2c019861f08fe068c1c78329009628d40c489d500da00e449e805300de05747308a2e80730e3c1a3834b068228941a6899f006611fc30f87cb006e28c40c489d500da00e451c812f0b6a186c0d184a30932289c515854b07f21f7443988e71186262c2bd8a1f09521ab47d884f480df1f2c0d1805302ba2bac743806510ea45042a7896680db16d40d180b71e663a1c43a854b0a9e289c7a8896680970d2c1a38a29007228e41a08a25069a267c01b8a310b6a1f2c019861f08fe186c0d1838f070a1bec43b89a10e4228bc02580b71e663a1c43a853f144e0fa425f84f08097187c30d84bf09e900e61a58341068e28941a6899f006e28c409785b50066187c30d838f06ae1d642ec8039146a1bec43b87150f62248474388c51e6615f405b84a909e900e62ec834b06820d1c512875906ae0d344cf85b50f9600cc23f81a3071e0ca41c2818913aa00e405b87b3124e1f74649854112ce027c51740398bb21d641ab812f0b6a11fc0d18f3300de206474387b110ca21d438a871b061a153c511825912ce03ac16a40378f9600cc30f861b069a0d2c1a3899f0682289401b8a3500721d443cb876714720d5c0368a290b76012c51784b509e213d405b807f0bc628ac24a8637076901fe1a58341068e28941ab8033069a267c194818913aa01bc3d887150e36187407c8a2280df16ec23f81a31242249c74387dd1f1e152c49e84a3144d01b623f849f092624f451582410bc605fa01cc34b068e00dc51a80330c2611fc30d83850072127c24d8493127a289c51582410a9601b43d1867708521afc2d088df095212d445e8a2f077a177428887150e321f0c51c406d869600cc01c849f0c26186c1a6879f00da168426e805b089501b601c84031f6100e61a58347006e28d4019861f0c26186c1a6899f071e0e1451485bb00721bd4381806d096a16840378a3900fe18042a5854f0312289c4b38f5113a901fe1fb84b5069a0d2c1a3899f145216ec3e580330c3e184c23f81a300fe14bc1dd845f1456178c22c407f86960d041a38a2506ae0d344cf8a290b761f2c019847f03461c547d884051456178c783406f82fa1f0a036c34b068e28d43e580330c3e184c23f861b069a267c0d18341144a0ca41c28a2f0a82012c51c8dc10f862a3c33986ab0d5a169c5158a1f024617741a982370312183419589d51046259c0958622809715043e5803308fe0d341a58347133e068c1a0807f144900e61a586bb0066186c3d18633009500de3e586bb0066186c1a586fb006e1e8c3198039009719ac34d40398c26186c21486851d76168201bc38f0066187c43b87150df611fc30d834d06960d1c4cf81a3068228943a887670ed61da47638a391fc2194c1ab84f1144e12a425a8a2f0a7e177c3d88923124e22fc3ee85110b760ef45148035892628aa019c34706960d344cf8341144a0e3c01985ff0c1216e42dd85b5145a28a4518803514720d5c01b8a350ab61bec43b8715007228cc744892511261af43608677047e26dc50b876b0caa3b1a01cc68b0c9a18544db403786960d041a3803514720d344cf80330b6a28c42dc8a2d182e17fc2d6810d13aa17bc19385590aba259c1748a27145e1c645128357033e1f8447b403586960d1c1a6899f006616d451885bb145216e451683850bda31ec2ac855b0aba289c51a8967006a28cc345869f012500d6174838506960d1c1a6899f0b6a28c42f687670f861c542dc8a2d0c12067c1cf88ff046e224c50f86bd0d5a19dc7d889b680670d2c1a38035144e00e4519848d006e01b41c2806f0b860c9c04889670102012c0198a39145a37142ad8a2f146a177c38c8752810314ec1a58347144e12341a6899f03460e1433b87990e2e1af43a4855511ce1f0c51787dd0bbe28e2019c347069600d401b806d007201bc2e183270122259c29d8033144e28cc246834d133e068c1a08a2506520e441c2804b14720d5c040874d0aaa1e8c51787510bbe3f72040ca3906ae289c519848d034628d433082e90c563a143598241127a02040598089002e2372048c53b06960d1c5138a33091a0d344cf81a3068228941c285630aae28d438b8a2f009628e403fc3570bbe1c64783406f8066114c01c803700da00d41a5834706820d341948391070a28c404e806f012201fc2b18716813b0d2c1a38035144e00e4519848d006e01b41a6899f068228941c7832907220c9c2e685c9145228b41d28545013a28e43578a1f017a239c410886b1e660f6c05b80bb002e0482048c34b06820d1c512834d133e28c4097803308a600d451380391466123401b806d03460ca41c883850c3214ec0378a2d00fe158c2ab8661145e18d425585d50f4621cc3a8831880ff28b429d8a25133e28c40978a27146612340d189670176060c7998a2f103e3a1c2aa889310ea28d429c80bd0bb6237449e801706fd01be1a58347006a289c01c8a33091a00dc1a6899f06820ca41c883851b8a0242019c34b068e00d451380391466123401b806d069a267c1a08a2506520e441c28a2b00fe01bc51880330b9237141938091945e15740c1896680df170c037832680ff0e143cc8a45073a1c5c39087c280df170c02586b10c5619c4330874d0f45)) (q (ReplayFast.packedGroup 6 0xf540ee8f3e821f10741008f2e821b167c42687b713a10356316859b01aa12fa083c0a500b903e62c2901c81db138482340df82e2033a06dc2c9019d0356316862b0b36306c25e40bf8aae033a05ec161185502ee2cc84bc81633b7460d8c74814319cc04fc40d0dae409c20d409d9e2a3a74633409b81d60672049c7b70ce21aca048c4a3005a02ca044c0f51f8902060048e0e80ff16f419c815c80fb0dc43e1406b89ae01ac1dc406f8d2e453c34d406d87121f0a035c4d700a718b425e404b86c2281201cc6d109c212ea01bc2551b2100d61f68ece8067000c1bc401b86960d1c1a0834d071e0ca4512899f034600cc23f861f006e28b42dc806f003624f425284a30932127c5198a27145628a43e583a5006a02dc05d811d0242020400b88cb0e260f6a01ac34b068e00cc00d893d0946289c01b8a2d093e28a41d284a514661f2c24c8329071e0d04512834d133e01bc2dc861308fe186c0d180350c1a232441188b902b63ccc2658123146212a42d185a50ed6102a01ac34b068e00cc00d893d093228ac2518a27094a28cc1a6899f006e28b42dc861308fe068c1a08a25071e0ca41c285e30bba175c2f28a39145e28c44ea87671342423c3e18a3514461c541708351033e3a1447c82371d0e287c0ad807d0111006e01b8033068e0d2c1a6899f068228941c78329070a012c00d8605006a289c24d8495094228a45158a3300a63e3c2f185dd0bae090440f8a39145e28c43ed876713423df48478a3500ca288c170808906a223f201ac38506520d341a3834b0682289401980370096267c51685b908fe00d4044815b103e224c01c8a3304821b0201cc329069a0d2c1a3899f006e28b42dc83410066012c1c28a25006a02240ad881f113e207445c838f003601bc24b849d145628a42f185d700a60e9451c8a310b6e133c3b386770dc626da01ac38506520e3c1a6834706960d045128033006e012c00d86050c2611fc30d899f0346019401a8a2b0bc617742eb8a39145e28c43b389a1211e28d451182e106a200e4519849d0d4e28a48808a1f00a6169c11a812311f900e61208e84806b124c24b8a291466014c3128f8e8037267c0378a2d0b72184c23f861b0346006c06a803914661f2c48288730c1a014c45288231452056c799849b0246049c0448a31144e2754032819901da3bc451783f7006a0ef422d4039811a267c51685b908fe128424e8a271452018c1d28053120a0ecc555401b933e01bc51685b90c3e00e4090896700d61f2c54c8a3300361284513406b8c3e11fc0d189050c1a014c4118a2902b6126c0448a2700ca01b41be4039933e28b42dc847f0346005c0358a330f96232c30687db10461de401c815a80d70234516899f0942127451383b31452018c1d280531719012e046838506520e3c512899f00de28b42dc861f08fe068c05b80bb023a048400b806b1466128424b849d144e0ecc5158a2900c60e9404080531556012c306406b81760e3c30f80b70242005c08e80d7070a0ca4512806f145a16e423f81a30f9601fc0298a290936124c5138a2b010221cc4658825117a1c4c03589d501da28bc1de83d7098a144a040c5dd0bca28bc07689d480ff09043e58a2d0b72184c23f861b0346012c050860d0fde3a1c0ae8123024e04bc04489d5146203b45178ef10bba118c515406f945a16e430f85450a9214f45138967145e126c25184a1145224f4519806f01be3e3c09380b7013e2752037c8a9103d00de019861f069a0d2c1a3899f03460d04512838f065200dc51984a1094a1274513893d145201bc305854b0a7e153451a8a2f12ce1bec43b83770cb61e145118a17016e0d4411e82dd114d01be1a6834b068e267c01980371466127451485bb092e28ac252893d0942289c309847f03460ca403780b71f1e207c41187db00fe18343a185e30bae28bc51c8a310ece1a7c61a407f869a0d2c1a3899f006600dc519849d1452129449e80530942289c23f87c9070228d4050865b003a285a037c34d06960d1c4cf8033006e28cc24e8a290b76129449e8053092e28ac2508a270c3e11fc30d8341144a0e3c194838500da012c451806f112e0e8c1eb841f077a28c451784b51b3101be1c28329068e0d2c1a08a25069a267c019847f006e28cc252893d093a28a402985bb071e187c2508a2700da012c24b8a2b0c36068c4de84f30df628d43e4860d0e86175c51784b51461012e41187f702ba026c01cc065011100de019861f08fe0d341a58347133e068c1a08a25071e1f2c01b8a310b6a00e424f849b092624f45138a2b0bae012c51787430a7e0ef441188c91e66224405b83d900db005c00d812112cd012e1a58347006e28c40198039092628ac2eb849b144e127c49e834d133e16d43e5847f0346012c51a854b0fba239c29c404b86960d041a38a25069a267c01b8a3100963ccc05b80330072124c51585d7093e24f42da87cb0c3e11fc30d81a3071e0ca41c286fb10ee268427a87150e4628e429583571cd6370c783810712cd012e1a58347006e28c40198039092628ac2eb849b144e0d344cf85b50f96187c23f81a3068228941c7838510323a1c76988750a9628d443b89a10e2a089451c403986960d041a38a25069a267c01b8a31025e16d4019847f06520e1451480390baa175c2ed8a2f1456275424c8495127a) (q (ReplayFast.packedGroup 6 0x1a2628f83268d0b15f426384c91c35194e3298e2319723612341c7950e15153e23a884a85d30ba42a746538ca609d413b8cca8ca729ec64a458f8b1e404a328c363010d19362e085e9064d189669a86471a7501ce46c892f125601cc496454f80aa153c7ae810a82f72b04784817a8c47149c1e7410382060972306c2770402182e7c88e5c8a27144c304c591064d181e1f88ffb12c607ec064803a8c0b1b7c39d46018f6e3a922ffc58509b612e20b1c1630622050a2fdc2cf05820c9206dc0db09750a2e142828b0649179e2ce90471dc20c7433887068bcb10bc31e8ef71e91178e31e842f20aa1bf42ef45e189e61a742ee45df87720ed424a8e5e8bbb3c7478d45db9e7a3fec1f88dc712c607ec02b85d9807615e617a85788baf042401590f283e70c9450581f30379174e3f590cc8ba3110419386c30ab600d22dec67f1e5a41c216ac2d5064a093c0aa45bb83f60fc47d345b982c2016a2dbc3e10c6e19842ad8f3888bf157c1fa43df88d6117c72f817107be0ee22dac7951d0516b636b906c86df0dbc861401d8c22186482d401980323afc4a94019803a00644bb45a3920223d4704457d997632f42618cb68af7173434287a88adf1db4878456d8c26187c29845658c722b4a2b1c80111e5153621383268a974144146823d1dfd15263a2862b02f6151e333825303f915162c686130c1e39f4204866f08a1150622f8fb28a7b1bf450a846320a914ee31b8fb68a5f0a24189451782c20332289c4bf097a1446290850189ae0c9a279c4c704f622ca267c645051a08f413544cb8f020f6a255c4c715a9123602e916b00bd122e33983cf1b16102a22ec6d10eda251a210c2cb1e410b8e1c3838f05060c820d3c3b702f6127450a41a58efe22c442a86710daa1edc3b987750ace0c0437484b08347186c56241a18c6e0b8a093c075160e108403a8b0708ba2a6c0d081a5034e068c57a83d500461f9443e812688cb17d46ce41a189fa068c57a8075160e06940d381a107aa191c0118b0f0fce14ac40380e315a1108636b848c839318b425d41a388ba18dc54d8075160e06940d181a70392130426b84df09a22b2c06087fb0fca008c1e88421154a00f401f804115722b6c580859b06b9108603a8b0715060ed4580843b008e0c9c3238adb161e0ec62c88a56839301d458381c915a2425c24641c9834a06841db83d103922a947368b010762038c40388890c960f14572845500162ae21d8c075160e13f42879095161d072603a8b07034a069c0d080230fce201c071803f008213f456d8b010b3612e203ac1a5034e06842108af500ea2bec23281c915a2038c4018ed10fc622b4325864721fa12cc5728b0f098218dc002861515362c4c011857307a22c0400583b10862122a22ec64b08b9129605e840a891b191c587447f84e23c0a232c07515f6141c56881c9801e01d423f8afa80eb108457a83e100262b942108af51e72001c54d801115a2108457a84c1091a13f41e7800d08a62ae403a8acb09ca13ac070c47708c901d60d281a3034e068406087fb0fca1fb4768802100ea0724070448d898206940d0848c891f14245958ff8891b2cac07144838b8e0c9a210c42115a2120c0088afa89172a9401e8ab889071084568864b001e2b9223fc64b15c9119e14881ae884306940d0848b159610843fd8ed108ce122c56584210ff63b443f284c508fe2b8c06b83a3095206940d381a11536120c010802301c62bec0ed83d10a1218e458786670cca00343a28e0f11a213dc498448b88fe2b8c06b8d2f1536120c57d8013001a2b9455c8045008600f45808adb154a03940b08af1051a3a9c06682ef05f20b9223fc47f1a5e2a6a243c29122451086262842088ff06940d381a108fe20cc2418afb00262b940ee8021036a1f9c138880701c23fe415582b1161e39d45784483834a069c0d0850707aa038c01184818fc6200a23fc1a5034e1f94010802303ba0f54572801315f5119e69680e288bb0014572445b851a3b9a22cc2911321109672c81d8883f266c15043f990a615c47688912874b3abc1d243db82f227e21eccebd03810f5e2f485a687a70d841b58142877b293c1b78142874b0cd41cfc29906490e0e5058e28870307ac16081d886ef19ac1bb437f98d6282a1bec69f0cc50dde31f9057086e084c879847511a21a6a1b8c1f503810d7e16a838505450d663238e0a86af37c41aac0471a850d4e15e8e8e8673187c76d432b8dae149c0ca432998c2077449f4319867e04fc2e8430d8676245217ec5eb09260c9a173c55f0e9d0b961468e7085c717c458b424187c218dc29386d7079e3ce423384be847f1d143668ab70b921c2a11ec361038a070c1768a04846f156c1e942358c9637d2119c3d12195089612d89c314d50886735855d0f8e373a0d6c385072208c20cfc6d7097a12ec2c0851b064d061e26f8e810c5e18b42068187076d06262cd8431084e10b426f84d1064e06240cdc5f50bf244d20c4c14b028a0cfc86f4187875a12f425c862f17d1061636986410e1e1a44068826b05fa03bc0184183848e07f41c3823083030b041678a0a82ff1fa40124171876a0edc2498e5e82bf0f44013415d835a03420adc41d040224d20acc1451b3a0522097c16112b600346ce814482571ad4094c07d0d61049e81f83a882430e441cb82a0823b) (ReplayFast.packedGroup 6 0x1c00984ad026a02bc262872114b201c45998c09185e31f40808509024a123a038c4c500e204040218b46815f04d4256846d109605d441d80111d32161c2c98673081621ac19388471052001c006851f20ae205421780af0f5e301401f8b828f5f010c5a18d5b155a2e8228fc2b708da212c006851f18ba010c6ac451f88da19cc2058e990b0e164c008883b10d60c9c15b884b001a20a483b90490fee00f401f8c08895b11b44258011056e00342568bf717ca415c01f8b7c895b11b44258011056e010c66e9057007a2e5215bc46d1d32164c339840b056e13f443642b788da19cc2058e990b0e164c008883b10d60c9c52c8135108e159c425800d135e20a400382b70a3e12b45fd804319bd12b642584ad0faa2d22256c1010f5e3034256812512c112b626284c718be26ec63f4125895a22ac3fc81248f5f040402187af00e32584038897a8f5f13142638d5d137635a228fcd67008631da15bc13508da19cc41d80111096003415b851f161a1af666d804317e9147e15b846d002220ec339800d0a3e2fd46899077007a2e7228fc2b7026a11b474c85870b26004441d8673081621ac19385671052004c42584b3115620c428f89bb20ee4124322864919c233dc4e38b968a3f004466c804317dd0ade807813508da20ec339884b056e2c343248013205a010c69c42b7826a11b474c883b0ace212c00680070026208c28f82b71092355a15bc2b7096622b47688b0916d22d0c59684c70f5d147e6de8d3316a236e435e84b2826b11b474c85930ce6102c09a851f10db27b41e7451f88da3a642c38593002220ec339840b10d60c9c2b3801302ea212c00684fd0a3e208c64f8c8719862f546458cc5096605e415b8ff0826b11b474c8593107619cc20584110ace05d4425800d13da0f3c27e900f10da04d40218bda826b24e4021813490db32344368c8e90e7234435a486b8c3e127424d8e8b0a660f3a0bac46d0ce605d420548498086316a0bac84908da212c0ba8011001a3a642b38013107610c4208886a90db130c73c906290d721ac436829110e6010c6a390eb1a9521ce61f90eb188521b6436804305b630dc61f80e517d521b669f8cd71a8e0394698486b9a8221a60218c3890cb30fc42dc0431a8d215616d8d30909311b40ba8007002220bc42588291d32161c06f482f85ea2122416c371064920ae0ee81b48d172e043458c1082eb11b40ba838f105203444238011000e3a82414c46d209619cc414417588da19cc0ba904b105320ec7d7897f201e13c20bac46d109619cc06880d3108e2a140ba91610b9e101a390c46d0c661a1c52286c5104e1c8403e86fb1d691c862368a45104e18cc3398e93081641b44f687210e2d209e23685ed1d25208e1f0863710460eda412cefd043a093c35a48238ce611b47d741e983d207ac192433583d207ac321833510430a6c19245e5829a018a29ec42f0bca1a4c1dc8ef50a7a13d240fc70312aa2b023f8c4130d01097e3f8825e899b0a4464d407f899a3dc403f481d876e3a5c1da48198ce62732408c4131cb625d2406c97f0ab20c9a403c24f0d65200e401864b1221200e5d6864717551fee2ad90ae8a0b130c28247f78c662ee23f7c0cb21b91fb681484131f011fae3158f2487e71b5c25d84bf0c6a3ddc54f874509a61a7c63d83f30cc1160e36e86710ef50c4e2c183470625061614881848fd30a248b447e798ea3c8c1cd81491a4e33b23f1c0d51f051f8637682e186a20aee17082ba8fbf131427c47dd8a122bfa2abc5570c99047e1798a4e80af015c08f47db85ea021a2a9c02905de3a82298c2ed05e6314a057c49f015d07c6317862b001e07c43a587370be6199c2a985308fb307c4315874b0cc618bc1c090870b5d1f2e33586331f311f2621b91008f8f18b417782f504d51f163218f2a8277022c00489f7027601723dacd2b008630623d9c62d0c5640923d8d14b081a10cc19347af82f2123a3d3c473064d1e8600d87a48f3f10c4880479b88e20c9a3cbc3010c191e5613a89b112ad1e4e3c989fa825b1ffc73384c7025a27ea3c2c4c704491de60b484468ee319148b18fbb05263a8c1db40db81b6034a3b6c581064d05ee2099029074e13041e8817a8ed3147c1e747678d92198a3b2c55918f50f1e2f883c68ec709b411e8e748eb318e4025c28d08b6446473a804b03891d4e3a2863502aa128633384a107e91d0e26f8ece821b1b5408643bd87120ef23a0c62b1e6d106e339841a8e7f139c605472d8c6a2b32342c6e30d09174e1ea85d2891711b4245435f85d60d7a110c6df04411c8e33587a683431c4c0d045dd898e17720c2c4ef03091c7e18b8c568e3719146bf401d803a0bf238cc59b030d026e1b5809a847f18d411f40bb8db602ea389c6371d511c1e31e8f8c8e0718d455b404b85da012a2b7c3410add0bf62e082fc8dff15646c5407580ea2c1a093c12715f51bee339885a8c9f0f8c32746f58e8a1b3431a8709068e2ada0e9c1d303b117ce39b85f30e691ba62ac86d70a4e0f8c54b8c7b097d1b0610d824b20411afe1928a0b03ea35c22b6c56d182d0e6639d8735073215b42fa8555064d1af645587f9115a3b4408084c7024a038a04bc001012d1abe3258de28d5b192c355c6491bf11a5e2f885f30d711a2e1008c4082e70e440b940bf8aa202fa24bc4970d71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235a46ec271224a42b246cc271035d1e9e29587a691af09c4773481f903e192c6a1481f9a8a003448e417b90fa235c0bd47ed8826207c26087ed1e621dfc13888b687e714ac1f948d38c6a3b1c2708f8b0ed62b02465c7e51235231e76787171302139480b48c595de3d842db90168fa718f4836452d8a5a1f4a461c68721d21b9245fc90911d922f636f839c8cfb1b9433e86868f9f19ac3e748b9853a39cc2778f92915339bc45548a784e21c0a452c1ff0f95228e3de86e488b71b64267845a8e831b343a28f770a923a341768740913f0e3c753423b8e0608ec45b44498b9a1122282c3d50a0916ee36b86450c6201c40f687d91e06433c4e982a28af3258c7fd857903f63cf41f885bb0bb63e6c40c849f0075226e14688888c0b3b7485786050bda1edc82947a79dba42bc1668c670b521e9a44cc00503da274c3a942af83da198c15785ae853f1bd414f8702912f0d4c449cf0f0ca2113a448c9c520a5223e0ee82b1137d2226629823d073521de14990d887df134c0cf43eb87de0faa43ac40d22962a22241c49309050f2e25a83ca85670acc1588d2090db17b439d486b9e0a052a424c38907220c82423c33b064120f65f58cfd08aa33fa33ec5f70cf920be67e8829801a2faa08dcdcd02351e9e75690528f37084c3e5472f8dae1ccc3b28e7e8a830f7441385408e0f1cbc7bd419f8dae067c2c684bc8c53431c7bd44078ce6101c231c4610f3508ee1a0823a87670c2c12e41c98392137c31483b282a318f433787070d26054434d434b88c61e9a0a8c34b02a1072626f81c90771163e307861109e901ae2c0806a8a2719cc205840d08c205d2288c62f0d69054e26b85110b1e144c0a983ce904f18ac1da482394b6052240cc5c71481202e76e90af0b2229020ccc08b001231540cc47f3893e1fca197c32f0f520d1c76547d5999233343c08cca8f8737545048d428f6b3efc3d7c3430439103e317840e8edb0ac411247699d96436c53a472f8c5e12f2280c5510a011c9e1258f588e4318a454146bd864e18dc32e405389ae014c32e468988760c2232ec4d71f91120658484812195153630d861f09ea14b61ee83b6896714b434443eb87d60c9a00dc01b0f5512b6216854c891f37143bd446d8da20c121ccc4c704f222ca0e5c379073101c636b8fb68033004400c80af08da19cc00680711d26102c00385670822072c5f58b0d190a42e4260855702c2122e0218cd6839702bc236867300e2102c2088e930ace001c0098019001a072c61190b9161a130464e855702c210ce0218d30839702bc33981cb00310ca65948223807a2c82038c07108da3a4c2c485950ce6102c00c83a3015e12a439089ed08a20f3c30f8533095a40f424740718916006605784a900e211b43398019065241dc11143298032038e6a0800d10d100660068823003201f661c8067807a2ec200cc67308da3a4c20588230026006467a84330c92345200cc65d015e11b4339880b2096211c1e68e93081616544118567000e004c254800d13da10cc1e7807d09fa155446884b30d7a019c0ed80190cce18e431a832880cf22b43f28ed101c6019c64f40e3915a3b443f28649198a019e080802100ce038a32ec46d1d2619cc20588230026003461384330cb91af65a8864916d51ac6259889b1611088e4d38823044519f639790e68cbb192462f455781a620bc067448b815e11b4038867309520e8c4d38223815e12a4038846d0ce60f3c5338e93081617043908450815f11b40578e92839f07048678824824b09bc19d826a815f02bc09283a300e211b4339800d0026004420584110b82088c82584f110323ddc31a861d00fa18c41e7848b093a1be41e887650cba16540e181ce8a3f08045db422388da19cc20585c10822004c0578125074601c4390851f091e01f411186bb093a2734228855707a20e9c6be887f119e164c33e45578ce6273403e86c908da102c24e80070022004c038800d079e17a44d385330aae155415b83cd070a0e1c18b82a903fa09b4326c62d0ccd123e2368673081617040038013024a0e8c006848f0b2a10cc4f68451079e127435a86b103061c9c4dc42238a3e1c842368673081617040038011002602bc09283a300e2003403e849d0d92114411183cf0bd2269c29985570aaa0adc1e6838703fa0b5c1d186670c6a34046d48b5d0b460f246ec8acf03ba286a2c9ce0d0f023822111c46d0ce6102c05783a30e42170403e849d08a20494038800d0026004428f841107a20f944f6880b0bda073e3da86b90446073a28fc0af024a19cc00987210c7218c45f084ad88da19cc20585c1024a0e8c2478595086627b422883cf093a2bca247c46d0ce6102c2e0801300e200344d385a5079e17b435c86b10d9219641b48738886711b43398595101627b43b443e787ce0e9a0e7c6bd074e221442c887d107a001c0e7804318f240b4627830b12a1073e69c8d53168a077415881ce885300f45e1407d80e211b433986b50d62209c03e42b78f8608c435c41758b1a1db209ac43308520c9a057c0af024b11b4339840b08da04941e78e930b1a27b2092c07108da19cc29385210a323a4c326849d025502be4118de680e301c415b846d1076212c00687211aca010c6394071856e11b474c85870b26004441d8673081621ac19388470ace212c00689af1052) (ReplayFast.packedGroup 6 0x3ce226cc78111e912260098abe85f70f8c1f282fa88df010c40f406d8a4e148428c800700d90d3e8578edd079e15642c88585128904ae2c2812b18e905960b28fd285f70c9c2c284b90257172c0ac406d825618d403686c7064e0ade2c284d880db198433282fb030607f403686b6825704ac36486c7064e16140ac85cb097a18bc31682b7070e3f940fe8666825728fc09542d98c260d3a0bfc60f02d216140ac41538dba24fa08ec29700610086080802081e715f434284c51c5d03b64d882d901e604740a9864b001a03b4000903b16b237dc13b8649111e37e42958cfc82a70b6407989b10bce00344b4411d8c9603cc237811d0c6e054c0bf411d937e0b644d880f30bce275408e90470982122400681dd1bc632a413a88e308263de46fa448996b23e843248b62823b12a44a38dd481e70b64079800d023905fe32485b0823b18dc324864b0b6103ce16c89bf091214bc4e888fd13620b64237852d01e607740068df307aa01045db817f082204741d3827110fa232c28b40f393620b64006864b00822ecc0b086491bf21b543db80f31bee170c13b8a1a81e71d1454f873509fa0aac07985708a5b192c00689ed111e09dc29649ed8012345a4e8c64b143d14be2978a0891fb192c4f6452f891226fc16c8a05144e14bc32588fc82ff07740b0862100ba07fc046817f1fed23f64d882d914263b841388291105620e42e1c3fb0986283a297c64b13620b6423789d11dc20c7429782910c9223f400685c31c85289e3258a1f05b1289638f8a23935a40441924a1f801a2d62244c48905b228163258a0489131224504c64b13da0b62244c64b09120b64504800d10ce32a2504c489137e0b644d8800d16b232a46ea84c51dc209c4504882a891326fc4d8812305b211bc3a88a1f001a2db46638b1b16320774262848912ad287e16c89b108de27440068ee104e2048c3a88b6d198e2c6c58c882b098a122250dc8391055285e2cb81930289284e0068dd494130fec41c4a05801a37ca4fcc03f176927de0038df093db00346f149e9808e207a305c2770c15275623782d9001a37c24e8c00d1c3d095e11586c904ad270e1158324937f000416c49b188de207c16c8047001a175218fc54904e20c7a4d3c883130d267e1ad844307d240124c5c833036916c630a8df885b316c416c491980222faa16cc2d90c9630ec0038011123209dc8078c4292332ca44478bea90cf131413a83fb1072215c48c4489891220e23ccc0451bc916c602285b088cb05842ce903b13ae256c07b84648b6311bc16c87990b6112264418e6707560ea4257848909611e6613b8e010ea22b1c3cc45b18b6217563258df08b6300440038cff0aff223c5ad453f960a219a244c5d50b6214fc244857e92ff00f44bdc045176925de88a814a92eb247c28b844322a925a63258dd48ec319c436a87b71426170a16cc2d90ec230da4a3cdd92076149c56b4761808a1d8216cc64b11fa0b623ccc6711ee90b6636e867108de251c40f831d1dc23dd481987bb0f6e3b8479082eb038e0b6400886aa8bcf16742f38ee11e420c747da858305d60aa43cc83128ec3192c4b4846f128e207c6eb86350c6618b4315846f038e3b84790831d05d640cc1b687b70ec20b624b4c46f1d2a1854553496789fa40fc4c3496184ea223a22ecf8b007218d4266829108b9193e327862292ab0384311452da01e39020a9c6db0c6e09041f0852d09ba13444628153093a407a4a9c55b0e65125e33887b7092e024a3bac6491a411d8600887608e0b19245b945c38f6e1b5433887050eea170c3d549518c8e38b24a3c04308de011c61e493fa06609b249ec4c11e71248e36288c490870044688477d8c6e0fb4541446f907611bc057c0af0ebb192c6f9454f807a2eda237c64b0a9e1df43ae884d0862212c421822708de00246c38d8501ca339a421c54f0efa1d7442684311246153c3ae80f5108635cc0728ce29087153c0088d768a9f192c3ae854f0efa1d744268431125a210c3ae80f5003224f2421c77d0eba03d442684310822167c00880031bc62d646ea81dd108632a40b0814501d2145c76a83cc87430e84541475d8eba192c49cc0191a851df649c854f0ef9089e2cf884b063a089a49eccfd01ca375249cc64b0eba1df40068d428efb192c49c40f58b3e212c33a80f50ef924e649c8019176524e600c892f807a30ea3bec6dd063a24bc2fb877c926300f461b492f9e420c747e2814a925b00646f1492b802224a661d8927807a2eca07ac59f1e420c7407a814a924b0ccc35949238032361a489c63712263ce20aec39702b905ce8028173016516f65aa81dd0b7924863238e1c92371924622475d8c961d7248ac6491bd9244e1ef8fae8ebb00643ae4905807e010c5c0475d920a19d47ff86ab0daa3f844708df70eba378a488c43120ee103431b83a107691d76261875c8a7b178c29e490590761e7600c8df2880f0ebc26b840687af3cec7c584cd07ae0d0487843d79e763e2c01c879d07ad0bc63a782f105ee09aa47fc2011e6123f636e8ec0903f207c6a2800b123923ee3688f7491ef10443e548f5a0523d7c377481f903e34c2475c4431e9d08ce3f28232906f20dc4a6457b9eee3cd427786f50af62b02473c00707c21d02472c4c50409237e13a825a906b1b5c1ce41b3840220d40d948d78602)) (q (ReplayFast.packedGroup 6 0x158e4b78013080e010c2be85630cde10dc7bd8d428ac737ec00285d11bee350c6f1859b0ac623f40b08721828a066c0ac456384ee1c8418081491bea32a40a684c920b2158c06247218faa132465445d19a86014e218859b01aa17440298721214d15f60028013080e010c4cf86770cde10dc82b82d10ace37dc6a180bd1be632a453f857c933f25bc00984070086267c6fd8df71a86004c4b78a5b02c2003c5338a75958629c610c8627113d299e1cb81211d4d296e13b8de31be60a9427b84c30faa0c046fa8ca90f020e6453c856705be05223eac2771cba040c42b87d50f021ffc4418795217e030c00f8b6e933f00146a1877d88ba1df431b881d1cda0fa43f78ef88b332abc72e44078026249a1f6c35b0886267c1f68f4f02c234da05dcad30b32101c05d496f92de004c6ea496f921625bc0098a59987628d60228df092df28d433a8013195209d452c8de3001e001441d8cfd16b237cc08084c512de13e252cc013187619d451cc911124d28d60098a39146a2ecc0028c3b008a37c422e8a418086350a51ac013146a28e46f18c3b1be62ecc0078cfd01ce350c0b080451be228fe2cf884b028a17e40ac4a39802624ba51aca3500da20ec6f84a3580da28ce0228c3a93fb27f42d64a318316050a517c89d1be11a3634686bc8d3b38bc0798cbb04f63c6c34e86ee81bb028c06e4683852e1a0a516c6471c29224622188909457216415588de945314b46fe433f867e3a9a513c6471a9927e602389f8943f191c5de4a1d8c8e2f1a50dc6471bd9283e5aa8ddd0cf633e2504c1930b412816190833b113d27b613d8a6a8d63141c35846898d1219924eac27514d5274614d87108d3718fc108869a871b052c1c681448ffb131c3fe49bf8c823f2456086f50f5126c636b83ff09a2140473f859112ab1af44a3c43b1cc914062918501136525162cd809e853f15ec14f493f8c3218442d0451d8da2134c28e455198ea435476e45458b3612f425f85510a6e17c42a24903983612fa47ec59b02c22b9c0a2819b01ee21042e848e78516448a471c61102b115ae337856a8a030fa428048cb8a5639fa463c56d0a6e17d40a247438b7201dc49d441f923e0f3417a841e830f1d0c34683e902ea061a448c4ef1e9d209e2638a8a88bb10c40b080bd1f0a401483b84a3104d0a1615f828487df19cc499809f07de05d2204c17509aa067a0c4c59b18ea3b742a884d7031210221ebc45d07ad0d2e337834b026a102a204c34b08111fbe2208ab08fd7200453547758e5e1d9600684888e5f004c0068abe88931b1422487ca8dd310ec72f467980822eda296c06d0a4f0034543406d801a01b2290c041177914660208ba6869f01045d84285850a09aa195c0191bc901be03790ab0d3101b600c806c848f091c2d342fb807a2e7a06bc03d174d01b6296806c813b32ac13c8e0080db01b404e82fb01ae0d3c008832b0ee90d3e06b834f002202743f58d2081af0bec036809d01ae0cac55040d781ae0bec04e87eb15411126224869885f70274397420385260c92036c52d003202746bc809d187a027410186df05f6004c1a7839d1bca1464237806d1c0638146ff8cab0a4e19e400390af16b61ba40ee8e0120e2240c82c4519813a369a1a7c013013a2c0a036c6df002203e403690af0fde0d3a036c5190a4201b2101c011013a1d940e386490406006470147eb8026080a3b2c09d00321cbe0098da682b709dc3c0815a8d130b9c3314623808630f22f3c3630d6d051e13790c5028d0f761ee86888483094443742379dba2244857409d808a246411b809d0c4609041954237846e188a2d3c1c31a9207121b4c2931e01027604e83f706d2179c4f442fb8bce11ba04ec623048220643118241008a0fdc1b486df013a19e429390af0dd216fc39789c509f6169c17d87490e661fac44c80991ced1cbe85783f709aa03841a789e88dd316fc37484d312a9122632483e3808a3112036c0e1064e0f8c03643698c4612240e383688c9f138448f4623808a246c244436d841a02421b4c011040508de24480d7038e080e36b82370c62149c0038679097616fc1018ed901c21a843a48660840719e436b85270976188c1f187650e5e1cec32c820306d21ada11bc527000e1b5c33c84bb0b7e193c76c80e10e9208dc399836d0d4a2872327c6790dae149c25d85bf0c9d1fc63c087f0913301040228b809033011461c43138626179a3f7c4d501c11ec60b088608b070e7c0e243139dca167418e83130b0504c631c86d1053a0a54270873f02610cae36b903d0a4e18e444d805106561d241f287eb0e650abe00282ae8ed319143b4427d8d9a09f2095c60f0255059630c816481e70e8c079440789a2101a1ebc63507ad1e9e00988988ec71a44463468586c60c820a8c42f02a107c616081f08c531b643b143bd870e0ef229ec63d0a79173600988e6865f173419745e18cde1ec21e5c5bf0795175e78a87a68ba3166c314406b885a01aa2a9c0ef0aa516d633685b48adb12d42b643c7892a0f1a1bbc5d706ed170e2b08f508a8318d479d42278c722bb207ac22701e90d162138540848f0d143f7411f848e047a2d8c6d9194503b60d880ec8afb131c2f0427d8c7209f2297c43b0ba1069e31b81a68a5b14b412089d3118914b61f086370d8e14b42908b168a5b39ec80f84771032) (ReplayFast.packedGroup 6 0x2f44260816101b508e636d859d208e3114569839d0f6e048e3b985c90f6502b60228099011e006c0e580ad04ee2d6c01e8bb5047237941ea81231c0a0b746558161001e299c43781ff0c8e25044118e0285bb0eec0938dff13c216b451741238776411c09184c1134d08e604c81cb0c8e380c0efc6371361049e4d4867e815b006c700408f811e30fc0e5808f1886071c59481df011e25bc04c808f0396006c6218c3d0c8e141c0208b81188a0fb461080ad1882311c3aa84f90982107c5e8408f8396006c04780451c0237f40e38de506b22d6a091c75104ee048c41c8857036e06d472e8fdf04720d4419682dd061e049c29f42238e463d3a047c0450132088c007808f0036072c6fe8cff0c8e141c70183ed1bfe3084702878109f21d5465584c1083d088e00d897e83c700f45da408f80360114700404d80822eea00dc0990396006c047804d0c8e31143398944826f191c5fd406787aa166c4c383a709821044383404d83c2019c026813703c619cc1ea859b05a23dec4a28411074e2214440885911aa397432383011c22256c82c8cb283c720ec339894503c504de3398945026d05fe01e8a1e80cf166c03386471bda1b5c4658a571cfe12f40bf87b102b1078633989451459023e00d81cb011e071c61f8b291886077e1ac8c38811f0ca4047801b0132072c11181df0ce6071c0f08b5d07aa09dc1838e07086e415c05e85a3114a2502183ce0d04ee0c1c44288810fae216446a81b71fbe41640ff82ab195a07bc561430796ba19fc8668cad03cb104425241e18776130c1ac812716ca2a744c782770fae21640db81b51cba3f7c11c832d060e0b740f241df8036379c33981cb0132006c047832904462d5c024827707ee0eec0938def15f210246f4843720ae0b4405e8567054a168c27b8ca71cd222cc53785dd0f260cb41838783084607840ef88128813026400d82770f0213e4653800f094a05842088a67142221ba111c0670446071c2a7835987aa09dc4cf84c30cf614145ee8885110213fc42c88d51cba1f847ef43299c122aec5b081cb0132006c6f583d50ce60ca48668987082212944cb432990fa220444388b1121e141c086c00f1a09023e00d80990396023c2cf810d065229947038de916be10242828e10865321342088067007a2edc4f9800f1731043642684110b3e0434204832906b2286c4f985050c1b003c68344098cea264c763432996ae2d744f9800f167d043633b859f0cea21d43b9803d17622edc59085051779023e04c81cb0b3e1d4455d86471c2a264c49b401b8132006c41d871900a6290c152821b011e16ac34587a1146e310c056cc410f02311a047c0990036072c029804d807a19cc4a28a1e8037023c5218c410396026400d8a43011e310c13b8c470f021df410d8b810d161e8449a8a37009a0484056894a811f290c0868e0703960264194801b1486043470482770b261df410d8bb70a3e023c3d0894b146e0484056410d8132290c086803d0efa2ee2086c10d01321df40e5803d00362efc3c0800f1732141c3aa84c11e1a00d425683b38b2a2662086c099007a1df45dd401b8cea167c4268693085a10c40868c4318822e0434582770c1a006c180877b0c8e1b54622410d8b3e1a4c4268431007a043450f432996520ca45ae822308ba290c59d8b6116be13e45b24329909a10c419441878812027a0b9c00f1a19026604c8d3f0132010c61b415d81e6261a050c173130a401204cc0a11802028404c891d1879026605081cb013204ce3238133188902ee3238c768133072c050896d1652310c13b80bb18720f540c38c4706160ecc305885310ae214448281ff0fca220c41880990cfe261c1d381b517a2130420881db00be023446880230cca03fc0ae8090830f241404c8ad2817702ec623830b0c1624140ff8431030e18dc02f8a830cba128c0b9496d987e310c4b68c3901ce25be0078bea92db09dc4b68c470f22130448286371cd925b633a803f12222e02050c0a108dd20360078cfe814325bc05081758ce623ea050c043168225bc0e58a3d1a820f546a582770ce6003c66b86471a9a02842c682fb1266067c0ba880d09aa157464482a5020225b251ec6730c8e44b46a6496f8086351c021896f03962d046a0800f19ae19ec6a586730c8e3ddc6a6499f8986261a4b7c0430ce6244417d49379c2e440c70a49038c5618bc7db41cb9216004c0e58dd49047130436b80da8fab0f3449b891e8f2b19cc48845d1802630ea0e5c013039630ea08ec4ef0d22247c08e83cc8b8b004c51a45a5801e33f22bec6d109c2036a0e5c013039628d22b1c1b7036a07fc0ed899f0b71007e26282750ffe220c73380c3018a0ea457b814d003e159c0a483010f2913e613a84c7104e1e04478810311661ffc203c3010ace208a0e5c0130ac6072c3398a410b361b444818c32839700142b18407002625bc2be84f9039610dc82b82d10bd632a405e85a50b8a30aa0e5cca91be6003c2e880430c5e350c0b087d502c233f41fc8df9147a0c040a4893b0b2a02240e54a3da26607fc31085b908562cd44cfc8d102a9174667e80431a8605842e887d584e23a9c1cb838f04322b0a2e8c3f91eee37e21fcc2b50a120fe412d44f984ea37cc6f184c509f22004061800f19fa04045ac44f9898a19cc27c457d8c8210c454186731479))) (q (q (ReplayFast.packedGroup 6 0x2b40368a40819f033c61f80cf021a03fa06cc0a70b71033e087896f019e049408780f3021a006c023881f01b21b64165800503de09bc59483170cf605fa067c10f021a033c092810f01e6043400d822318e2001459886570cf62f6422c8c6e8447191c092c5d1021f0114086800f19fe03cc086810f024a006c16586d904de00140218b5b103e19ec0f7831711ce3802092c125021a380a092c647021f1714086c10d187e006c079810d0f3a19cc09282231c1a382c1658f83000a39d45ae827107aa0b744f1856b03de382408781270c4e2edc6568ac310b5088e1348e0a824b0434323879c821b03cc1d0810d003604944b7417f91ce310a092c647024a19ec0028b28824b19cc5c28bc8821b0e840bf80f30036049408684c30c8e088c0078d070596001473a8b3f04e2261c44088d50ad61bbc3c08d028447003c684410d8ce627340864125874219cc079801b0446130c33d89f30822010c01e87f5081a191c11c86d905960014092826f164204fc6154239800a2d8a111c3a10ce603cc00d8043007a00141f684190cee191c5d282cb044608e422c86571569088e5dd8b610446102220cc25913ca297c3698a5517762d8482b8437017a102632b8cb087db27346a543a18742006461d43a1803203cc2d286730032006c1d082cb000a39d47c18b5904e2290401e8bb313fe130c531880114d615ac1118ca8874300641d08df88793010c6af43a1803219cc0218d43007a2ecc0028b59139a37dc26187dd14c61fd42088801017a27b4654417f803609a40bf80d904d203d40e5c043144d05fe00c8c3b003203d45204125800a2d0432b867b191211646a540f381e605fc092881918b10496079817f0f3103ce0bf8de702fe30e400d83a105961b640e5817f0ce609bc09280f30b62010c6a08317078707bc19240f3859639d41388005001e1c5467d8ca716ae141c08080f31202129c80043a182fe286c0e5417f83960eec00d817f03e31b6416586371fc207c40f78e7504de04945278325131a0d9c63287350cbe196c72a86b682ff072c06c81cb02fe191c1acc0451c0505fe00d86731f3e03643ca817e869b00f45de41cb83961742196c5ef0339088e00d81ef1586086419e834304cd072e0098de3146a19cc51c401b8396006c60841cb803625940e5801b0ce6088c196894510f10cb600d832c8447006c4b281cb0036088c6bd84190ce621e47bb800507290cc60028b4c8447006c1118d7482471edc36d812309790cb60218d2886531b6c80c422384460ca400d89648653006c218867320ee10341e483a08447006c01e8ba28037001400d417385ce19920aec0431a7d03fe0228dfc81e737ac7bb8dec813f380c8378e008133110c1ad889102c2299c048805c803f110c111401b803630dc022801e80cf0de449d401f80ce19dc0e5801b0132027c00f89fd12a2007e335859b128a0b4400f409f80ce072c00d80f3013e41bc4a840f38396006c07f8b551ba603cc71381731c5503ce0e5801b00ce19ac04c832920ae0b4421b80bd0ace03cc0ae888511021f5c45888d5096218cc34e43298396006c214803d178a19ec0078b9a80cf011400d8dd700ce027e00d81cb0ce61b8c45089f5151d019e07f801b0132072c5aa83291bae19cc41d859b013e39f47bd845308e224841ea806710fa221c1e2864709fa38cc71a8e310972049c24184d5197d0ca60e5801b01fe0ca20b9c67b02e50ca66e98dd9001e283a07fc04501fe190400d832902fa375a194c1cb0036228200fc647003d03fe022801b013203fc01e8dd700a62eba07fc04501fd0c3e114867d03dd0a7e362866b0f961a6485690ab069a227a099c035095903fe00d8dd70036026401e877d175d01a62fd83310649007e01e8bc6803701a400f801b039603fc099900f165230e41ea864708da3114620800f0c6a0c1c7e18beb098213844428bd110022752099d00f165230e461f8647026641bc6224133988e31042b983d51f86204444083c31fd903fe00d89d30036007c03489bb165230fc0e586470776311c6228fa303e215ec14f8bd1098209d478c88ab0ff2003c5358bea819f003c5f94069803e006c0e581331879007e022801b003e072c1dd89d3201e033c1df83c301fe11b46f28b5b145e003c31a883d060e130427083a9195621f4080806881ff1b440568098819f072c04c801b003e274c80786d10776033c2368de516b628bc07f863510720c1c27084d319562b643a943078e8a1b4438486f51ba103fe1ea888b1106259c1e240cf8da202b606a8a5e803f01140e5801b013202b400f8dfd16b600f45da889d060e37944068b5b07aa00f45da8507129e195c2608cab0e06058413880cf0ac603fc0348832860f1b343e9857b137e0c1c0078cab098222ac67f82751cdd0c1e36687d3137e003c26090fd19fd007e00d8099039619cc18386731eee19cc3238239007a18d452f8bbd122237b41ea801f107207946598161001e341c4a784c1123e033c13882970de600c44774069910e1f941e280690045079632b860c803f220c00f81e5074d08e6339864704710c1e32382dd9eee382a0f2c1e5196508e67bb8b62815b403c00d408f84a216e200dc0ad011e006c04c81cb188630f432382390c8e09dc5948c47188a1b5c007839d188201045c082dd03be30e216ec12709b2) (ReplayFast.packedGroup 6 0xab620b81dd03671e040d9417192b624ec77a8a0881330264339891281330f843488011000e00340e382ad02e202642a3c409103d05c679c84eb07c21a4480f8007001a18dc7cd844d02e2127473d8f6115de060c462853f8e962c7c35b42ad9e7213ac27283e10d22407c003800d055a0e1c1cb838f050616c41188219118a12744688035089a16e407083231cf609b43178696855b407c003853f055a1c4c24e8e7b1ec22bbc58f81830d6d14fe00383e10c6e23143a785468a0b07c421c80350dfa1f3c267c64b04fd10e621c83e91f3912b634882b90cbe22e223bc1cf0469049609283091ed20fa472f41cf8032073a134c00d03c5097e3248e1884a7011462041cf8022071c1f08f39203e1a4427284eb04be073a0f1c89903c630f20e7c3e10d22073c79c84eb203e00341b4825304d211347cd8713093a168473d8f61163e1adc4ca81ad0d0a052c52e42699e7213ac32283dd1b0612cc23b8e7a84bf10e472f81d192461b1407087bd1eb5073e1f08691203e0034322845b051a14fc462868f038902d628285630cee12b412f82690cee12b4006864b0ae237dc1b48009000219dc2678a13001a12b4322878119fa0ac41ae879f0ce6440423a89b7039e109c09281f5016a16542f7808b054e1f0c0e88a7c8ae3192c0068dfa899f19141468ea70b4e10c44ee862f099e09b2134c1c70cee12b412f86450c92192c2b88269187515c629f8c688717071478185a70e4e052212fc5710eba16942b885c50b92192c61d8df71baa37c467e87810ae60ac41c587c304be1d7a1c5c38b048517262b8864b1bf50e2e000836902c23a9c13882990ee2096c35f83cd10ae06442608e670715171622d86ac8b4b15c4325800918750bfe32482fe8ae315c40068c3e8ae300441b4800d09f23ce426084e51d42311c61e8c4312b2247444c82710a2d01a60e3864900d2365a2b1c9a30abf0034067442d885a0c241dc84eb07d510b6216842707d6250a2a8c0191bad141603280cf0a0a071c33b80650d5a14fe00c84f9095a0da43228f39203e004446284eb093a1134129828d038a0164753450580ca033c02285050a7d15363258df68a7f192c6f88a21124d1416022845b0c8a09a42828dd68a63032c437450586d23ce4272806509f2004475084eb09821914134901f0cee37f467f82b101c239ec27e84b31e9615c421d82710b4d13e679e8dc700ae181a256c4ef0d220ae479a829d07bf197c197870c868b19243258e4c84d33ce4275834507be09a21bac1c103ea2b0a129c3690c8a001c1f08f39203e004434884e509d63a8416b86e1118a1d3c318849d0cce1a8c2268d8304a6038434f90d1079e0c9430e85f506ea2fb415344a78d9e1a0a237c06d14510abe31c82ae88b301b42a642fb80da21720bfc2fb02fd115e32189d0887f186c3f7442980da1542211c5191b4d060e00d8182883f0da45a544198f3e1e52142c6cd05090bee02182fa8813011c311436983f20da21f6c72900350e86005801a872b00440d78f0b1bee06d61388301106e06d2067c0cf18210b6630782d883e318f40f8436d8022058428b800705de3a9a1adc35b0886058402e836d0c410cc679c84eb203e18dc1f086150ec62314363844c81330584533809914e9054e18e8152855b0384134c4b31cf507c621f84eb0771033e0678d77003225920f7c8831cce0eac1d484af08220f4427e80bd079d054622b8206826b11c436286330ce6081c4c0855f129204d457e85e0824b109c21680359cbe00d4193410f8ce61b5c318810f033e187c2138512821f13441d7851281e71b140a840cf8036217a034c64b0559006e00d80f300d207bc00981f080d301b407980cf003601a4087872a80d3049416580691e450496036872a821f0b2c55989df024903ce06780f304d2043c74f4269821e033c111c06d1aed043e0678879019e304400d80cf01e635ec087896481e7033c00d80f3001e088c6098be7000a004c5938c150cf6253c60e84c508b22f3a111c269121600140228d790ce6088a134c90b04d20b2c0078ce519e2001473a8b3d04e20f540228ce91f0627ac53b84c3134a2c42079c0cf01e6307c32380cf01e6004c60a40f38036033c07983951b1e003c67780451b3619cc4e68d9f0cf60cc21cac0131b2d088e6ba89cd072907be0678d8101e7004c3238d77019f006c06780f304460b2c79183a1062e0fb44ef86df00da30ec61c8005165209a462382cb073a07bc620832511ce16c4621812717a10fb600d80cf04460b2c79180690743006c1118269019e043c1658f2313be1b7c03686051d4a0c8c40f85230e6a0e24116898d0caa16b432d82190d6e11f4249849900be27e211cc6df0159088e07980cf00da23a20bfc9051801049679186df0c02049439a40f38472006c067817f05963c8c111831701e6043c4ef86df008a001413482cb1c0a37945ad839d03de37fc47383251c0216c40938caa8473006c067817f05963c8c1118069862e274c16589df15661b7c7f0853b0c6e07bc15480690a621d2c35186628447006c067817f021e11ba0bfc01b02fe033c36f80ad00da072e0228a2e82ff072c079412585ee274c29d82a8821f0b2c791826913be1b7c0568a5f0646180411687350caa2632079c04501e5043616182bd03aa1d9c19240f38036033c0368df10dbe)) (q (ReplayFast.packedGroup 6 0xae4368873f005e0342098c933030d038631c804b01c2024c2e480090a2604c432586490ae201b46fc8df106d20d8402381651a85144e325806d0a2637c22e4c04b00da19cc89786ac82cb160c0b085911d4e058400481650c5e036c26a8327014a16e402e8e590936127433245c5893a1ada2c3c525031e03f2070c0e10c96012c231c06d11c2350a1b0c6d720790386025806d038e118c0708015031a24ec1b3836100da19243258df90dae14ac39d44638096071c23181e28a27192c036824288fb138414e803901e20342231c06d0b3600545738e930a26118c20fc5ff0b9e03dc0a240e588fa3282025c0e50096006420f41f3a2021e341ae40e581ca02bc02540e58096039400c864b003e378a072c04b03e6192c1fb83310c960394001854a83e7012c0f98643003215460be86ac83e7192c02583f703e60cc62a88dd483e7012c072864b0126152c004833103e600442618c3b0c7219cc02185710fea24e405e801d0b05152e00c8cfc8663002449541f39a0a00446fb404b83e6012c14e80930c920cc20f9c04b03e619240498e7304260a7400f827d0b0e380c6f68e110ae6104c85c80470982247c6a643318a96382a0f9c33100960a7404986490082190c0f98bbc8b0f190c0f98e188a9741bc13e433180960a7432180930c92380c0f9c6cd20da09f20f7c28d0c5a09ac136836102c21fa428b80ef0f8e07cc753404b8c720cc40f7804b0a96281c282828d06f62a842b986491c221e3c70a454b8a9607be0f78dfd0a4f192c2938df2853f011c6a341ef8b0e0cc4282809303de1694109837b04e2192c2e28213053e37da2e2c573098643ac45984110efe2e1a2d2c5730c9616946fb800d0b4f011462145a58f1e37d4006825283df0cc42828e011bae130c3258df106d200340038c3d008635140b0801103de33fc7538857056240322c3c5050ae20cc40498e0d1c0a385c2c38e130426192c6fd829f9b8e0a7a2c3c78f008e159c6a7858382c22ffc4ad457185323bca198c571003e192c6f1800d0661122e109848b06f515c600f8de48a97012c049825e8a0b192c24b804104d22eca24bc2691be1122e33586c521590a7e008829e88fb22ec75340938c722b4c049847d0c922b7c6ef447d8c72152a23bc64b1baa107e3ac86ac87f30c943e8839f832224ea1bac98105ce081a049c0930c922b7c705411f882610543fb40938126047c1ba839f0eca003400383f7003e3b5c48e804502c2004462082d9082604bc2b390eb06d2310c14e8ea6873f024c08f83f704d10dd6049800d023e0cc600f88188567122c5f5411f81260cc400c8371000e0da408f800d15be0acc2048d4502c23a9c138829d04b6215c0f784c31a3e0fe4727411f803e047a1b8c01904d10ce658a8bea823f18e430a811e8663004404941859416070208fc649003238ea049d00f06d218e400f8671030a0cc4049910108ea0d7431885870ede1bec35c86c90d8e08bc228832514163f3a049c64b030a0cc435683690c720dd408f80930d921f441ab4185830a192c31c91030d5506161b48639003e071c0c2841f06e2180c19c8615073d061612c81850d590e7e3a782070e2e07ec24a83f486e318e410883710461061633883690c721edc1ba8185023e024c24b86b90d9211f43e885f11d6216a2198c3690c720cc43dd8211038207140fa839e883f1b1433886e501321a1c3dd847d09261a6a198c3310dc90dd63db86d50ce240cc3b081c4823f0da431c8363083e047c32881c086630da431c822f045608442c140e186d218e45058374803f007c07080ed019e18dc006861500d103862828477003e074407083310cea244a070c3691e72139400380111d42407c462849d1cbe13ac0e790d10f561afc33880e10f7239ec35c861d06c61dda198c505003e07441984563807a31a2282c6ad08ef3a4400f44438cea276a21cc8eb0886084c5e9837a885b00240b08a17072a000472f8170872b10ec08342178412282c3e8818d12750746367864509de1a4415c829d2085073e221879a8393191421641ad842220b20c2c3850532107a0b8c3cd0ee2247a0a8c06b120610c40e49076803f007c036863700e21ab205ac6970a6d026634385f70dc901be21c8034803f007c04c8677039e141200fc01f09de15ec79c86ac803f026405a81c7087207c401a839d003e1b8423d87bd1489007e21c81f1006a18f4335839d0d8a007c27788911ff601bc2fb86e5035a060c10386f1042e1a62037c6c50cd6180c343814f0306054200fc6c5073a19ac31e801f0dc2228c0d6821700dd02d604c8185087207c401a86110c7a291c0e886ac813302640d880b508ed026604c8235072a158c0b880990c961ab46fd8dd50af610646fb8bb315921e0413b8935007a10448808c3a872b05c404c8637055b3e0c35641718132158c0b882ad07e23fec34884c10c9637d46fd8df31be237546fb827712b10ab60b880990ac6192c3568df116b237542bd8df704ee011444781b5987606ce0048cfc82e302642b1818502e206d479e8ffb08223e6c2758035093a192c6418df51bf62ecc6fb81db036506d63258df51bf62ecc6fb8df1055a2d620b8c09902e200043258a5882e306142b186370132071c32586ad1bea37ec6fb8df31be22d642d8857303ba0e54023881f02c2005475381b502e1) (q (ReplayFast.packedGroup 6 0x18546568cb5091616920fdc50500c6012c0fd863f06f6042410982f305460d1c3358f7e871b3b5c24541fb8c92051c031804b071a168c1e783e308ee00342d3863900c60e340a3804b0b4619241e783e308ee14140068a8703f6123c70886151c25123e13c8fbd008a23d44408c45034a311a23bc64b0d5a37dc6fa8df304f23ef410288f5110206946fd43e39bbe376c6ec8639040a18546f043cf9bd2374c6f58de71bda09e431c89590c2a37ba1c6c64b028e018c0368dd51bc637dc6fa863915a6132413c88f50f0237ea0a3c50500c6012c32581471bae02746558df11e7200442ed84c119fe1db45ad41478c96012c0a38341995200340fcc04517a1051e03185050c92192c1a08459039e191423b800d028e18541f141478682012c28281cf00c6192c22c864508ee003479c901f07c2163c74b852f13660f3c0a38f670b6e07d40fc86a50d4218c4370873900223f141c6891c88ef192c3568df51bee37cc30a8279098e25646fd44599baa113600683e9808a30da1a0c64b0a0a01b435681df06a90b7e31f848a855b00ac02d429f80da16b435642818c96090a0d4c67900822efc5dc82051761018e0d4806282e718e40fa87670d9205ca031c63900c60064156425f9dd2099a0dac3b51df20ee2031c051053e11341f48281053e06d4025806309ee37f465584c516b6192c6f8800d187a010c6a2801119fe040431c825f0232122c7008e051bfe1e044be87a505be26dc1a08148889b192c4fb43e9853e192c24b429f80a20a04025829f07d232c465a85730f1e32bc31f85730f1e32bc3248a4719650fa61f48281053e012c03181b50b4607ec3258dfb07fb00341fac045188d07ee1fa800707ea081411a81fb02110fd678c88ab0ff208141fa800d008a3104594801106f632645f543f59e3222ac43d820507ea084c2a6857311ee43aa1facb5f130e37d21f4c1b500c618e4025829f0b460a041f48041177d0fa6102804105e32ee43248a4717790a7e0318526850306d46f780511bca018c6f3804b194e37ac2d1847d115e22ac48487f90a260a7c0258ca702120dec1388287050207ec0fa832516ae29ac0628047103233ec0a68d41062e28c214fcdeb0ae637a43248959129a235c6f6425f8c720a040fc81c2836b014432581b51be2097c0068c3d0086351432482c51c05097e02581b500c6192c1788df0836b06d414f80630c8a012c1f08f39203e20742608411209616dc22986a11cee097c1bfc5731e323a6c1fe41b5853e192c0da818916b106d60258ca91bf637dc23e88ab0ff2131c3228045036a29ac13886290d590a7e031837f0c92382c162829e86ff012c031864b1be60bc6322845907c23ce480f881d0b8e3d9c38b844c858b191436c8629078e0a0430086be832b131c45489aa8313000c00085d0828f3bd42d0406386fe08e41f4805100da192c0a3837f00c6012c0e38649032a200c0208e42828f1b7c1bf83c700c6012c32283ff21ba0b142cd81891dba051c0a28ead01ee3672162c3e9091e1b7c32283ff09a201441fa82f111120dfc1e38063009643740e3916308ee191444482810dbe0ffc26b83c7058911de322888905021b7c1ff84d7078e11dc6b881f5064a0c5c29f857910150fd61bf806307e90fa636f8ede858b149440583e9076a127433481f5064a315416280fc8a4b0024322888905021b7c1ff84d109ae0f1c25a8525028e0c9c18b83e90be20c9229fc06d0ada1f9a1fac645148e1b7c1e388890502180c19283ff09ae01440fa86c91ae21d9c6418efd1016280429f43c7850e45a20cac63911120a0414386df00da180c19281f50d9207043b386651dfa1d240ca89a10d6e0f1c24a800107e917c636581f50cd115e636383e90cc1123e001857886ff018c036831d8c962ecc01f8d4280c7181c031864511120a0414386bf128e17c4346406380960144303831d00da018c30286ac863b1b7c189831d208e167481d866d137a271424740638c0e01b40318f150d59018e036806310361ab2031c06d0d5a01440e3860700da00540258c6b0c06282c1bf84fb0b36161422380a500b6059c4e180628c0f01b430381870d59128625086628c0f01b41abc64b06ad181663586031416371a301c6df0c030b1c2ee45ff98ea271421444fb80c2017c0b380a306490f2e1e5895309f517de0368e4886ff002402886df18ea15dc4e290270b9610a41bf80608aef15dc76e406382d2017c031844718ea124c11bc13d0115037650580dd0649018e4de806300b61de402f40638dbe08dc6288861204e018a2fac22f08f61f0435b45f198aa0c5c2c8814a8bc30c945058d548bbb0c5c13745d989921bba2e8c1fb1b8e258c1f88f3d1ff6015c2ec45cf83f6371c4b190cf0f6a0a8c17b82068b9309e40d98df305621e121c5c06b0b360e2c3da8d190ed20522289c34f1bc911f62b989fa88ef3b143b387ae82cb08bc4e140e19be632a46fd8b251be1024e00c8ca88097012c04986391135024e025806d003e192c6f18639009601b423b80e10126012c017806d08fa17240b281fb1b8e258c08481ff04e2192c6f88dfb1bee33f46fa82b111b61fc223ec0e10002078c070804b03f6433c43b802f08fa012c017866f06c20dd223ecdc703f6087412786630cca0b9c0c3c67306c1059600180e0805f190c23e84e1053a) (ReplayFast.packedGroup 6 0x308a086c6df00360d4c25981ed207a18e434484cf186230b4143810c899f3f943fd874e85ff01b417f44b3891e125e611806d0c9630ea247c0510035120e23885ba856b0ad4402438b845a3c3a029c59b13a61c643498053071512062b8858288ef18e400d447186a60b2c55988931e45048e3388123225d116602580ed019d115e5d4803d18490ffe1a38da487072afc6d3434d8c7e0ffa172c2f505f2070a0f4c34d188903960f4835305ca0a341c180e4866b190c7ec8335030911261a981eb1fb20e0475781d906be070a213c59b1ef607e41a48158880f10447b6437583da0dd21fed03d0daa0ff21ffc1e904223f3a1fed03d03da1b3c1bac20721de0dd21fac1ed1e063b7c7d3820721de1bcc17343e3874235aa1eec0ed04a50f5e04c86f68733192402583990b9a0f5c00c8e5287af012c1cc85cd0ee90e6600f8cb50732001c00c8b79000e01140068b38873300441cc800d003232040228e508733094c0ee83990f16040400683d70032348a1ccc06d000e0e8c12983991cae2dec692827b03ba41c441c87ff127a29aa1ebc04517f90f3e07683fc8733335400f8e3c871b3ee48118eca86f7012c6c380ed1c710d1e0258d7701da37ea197c6471b6d0c7630a864302450c660228da6852b34c467980e71b4508ce270863511a60c1a0e3c6c100bd02c611982dd01da1b64025864b1be237ec7b2856b1f0619cc6f18df513fe1e040588df303e6130c61d89290086298c3fa893910021f5c2388295195205840e38003035200740ac41c7838e2d6400a88d910550a56261827b09e603144158567029a2d640018158816303b43258dfb1f0627fc2b58df50f021b640988f651bc619cc3f1831d126602c4070819f0ace160465483cb20b21eb447689090eb50a061e8871684670b7407686d9063208cc3258de31bf60a041ce8df4850315cc20982050f1e3dcc2608df7052a32a2119c31907ee0b7436c804b038e0a043258de31be6175c1ce8cfd1bea104c02280471876207c0008b5903ba0cbc65484451bee0a1447d817b04661522197c1b302c220e406d888320890c663258319000228ca18cc2dd003e0c643258ca901da37ec2b986d90fa60a0431b89470096071c5ac81dd0f2637dc3a28741137e28541e887bd0be62a7c15582cd008a13f4240882e86331b6431b83f70502251c3258df30cba0ffc280880b13d10b7602589a285af19ac224429585221c0a13ec431203d094e025855e844b11d411586b483f3058447e859b0e4107d60b08001001215f20d9c1610fd21c7c0d982831d6609aa0d9cea7064a09c48929010835303640b0862100ba029c0af41a780ee0294304814481a71334148854109c23e2c18c80d2822b0a4432783d681b3036414181150a2d03663f481610e3e0c944d680d882bf08643138ec882a71f940af41338ce21edc0a941318c6a297a08cc5b10dae166c30187e902c23b744ad8a57064a051428d80a301060214420813a81c319cc098409d8b621fa40b08a228097038404e804b0c861542070c0190095027e2138a150265018e366874709a61c22025c063009632ac031809f001a012c0fc409f80c6192c0258ca880c7192403181a7013a1b8c04f40638c92069c7018063013a03840d381a91bae001c0368119002209f467f827116b637f46f284c50ed906a607081b307ba069c04e8f39035a13a470186cd0e8a1efc2598732834f038404e81a7000e08940e7837b04e219240d481f5001a094c2628045052a1db4594425380da094a14ac0451231094e33582dc844b02740d386430c9201044318bbc83eb41bc6f641b384d203820d3c09d12be038432481a7036614b40fa8225001a13141fa820504a5089604e81ad1bde37b4008827d0f7e33ec1388a9f056213f412d8e6320b907d603680631ba613141f141b3813a069c07081a912be06ca0d4c0e10776018c22c41a7813a257c070809d034e01b40208513035213145db41b3808a01b404e800d150e311c1c6891a834f01b479c83e10022407c2718f9b034e14cc2418e7a81c3192c0708df0835b0a543218a0b030a07140fa882081c3038408cc95f01390386070864b14650386000864b1bf6133c04e8295068e192c08c81b3044a190c1bd829b035a09c4031804b1be6378c2b984c501c239a445583010f861fe40c88c29018908966fd8df51be623946f141b3813a1b44004839d013a190c5ac8cfd05621ab413e8271044a130418341198c960d1c2678dfb013a071c02581cf052a000419780631be62d640d9838d00120ac408082d70a6a37e408c8972865f190c4a382950da2406c26e868d065e0edc38484570cb217d435f438d8c86251c366874504fa26fc13884c1142a3c6460785f2868f192c0318dd483f717cc50a41038f023dac476409d8206006404e41038096040c3258ca882070274031864b0d5a37546fb86390ce63b1c13c8f871bf61e7456e84c7127207ec1bb8a211bea378c3c08a6302060e64400840683f7192c025863900c6173c5ac8bb31baa37dc04e86ad1f0e172449741478f0209e42648102813b14140fd809d0c7e19241c68e02813b07ec700804b1956051c6f284c900c6375c04e8dff0c92192c7018df10c7201b400386151bfa2d6c702882711e200443ff8a6b19fd07ee0a385050096192432581fb194e32cc654863900da))))) (q (q (q (ReplayFast.packedGroup 6 0x3eaa01bc3f7048a03e407585ed0c260bf42e083890506111c4d680370b7103ae2e083270b4205b421d80eb1e4103e612280c901f10916144828302c20f3412286df09aa1c7c192824d059205b4756859102890b26144828302c2091436f871f064a093420883cd09b6137c7da84c103ea02741488dad04e20fdc0f784470156016c0ff8d6b1e6236ec0d58dbe848b0f341fb824505120a0c0f7816109d6171c0d28621049a1c7c4d68218848b0f34144828307ee05841648245034a28941dc424585120a0c0b084e5072a0c9c50b81930266051418b85eb064a028c808824501150ee61488289050605840d284f10e3e187c192836d888e0932030c061049a0862196c9591b610b260fa8abf013b0fdc0b0801f013a06943f4871f04e60a0c1488325049a0b241e685c709e2187c2ad8559088e26b42dc82fb84a2095433442c987ee007c04e81a50fd2058438f827305060c9406482c9202206f422c82fb1f56186430885a102b10bee04e83f704e6058400f81a50fd21c7c14183250592404422c85b904aa09340de87f305d2170400e85a10bda1ada174c16101d20512164c0c9003e06943f481610e3e0a0c192824d041a03ac79082e90c1e18642e082c885d3058400f81a50e3e111c309861f0b420b260a280e905770aec0ce40eb81920584130895b127617042f780eb088e3f1430f82bb80023eaa126c161049909ce0b0801f034a1c7c3f4826b0a2e0bbc1928273049b0174126862084e7058400f81a503520514770891f0b7e168430985170aba13c413582ef06da111c06c8ea108ce1ab20d4c26b0a2e0bbc48f855d04da07bc0758ea100023d540d480d914e6026a0d2c1610dba1b4c0998265062e247c28b855d09e2183c30d85bf0b8e3bb47f9805c826705844ad893b0bde168430c85bf0b820f3402e80e900523eaa04ec01f00da1abc04e83cd01f3247c85780f1059200040d2409d83de04cc0d284d50dbe03e40368161013a3b742c88327014a017421e8234813b002426a81610dbe1c7c03688c7013a08d20fac1ef0741046626a816100da166c0fc88fd1dba046446341b380da1752099c4c100da268c36f9029110a1f5c09981a5808a0432099c001001206ca06dc4df1b46036c61181f9063104be48f83cd05ea07d43ea8ec302170cec3a141038c72120204ac06d17f101fe003812f02c2183c308846b05f63eaa03ac019065900966d48dad09860e8c4f983ab004a191c442888107c61f5c42c88b111aa01d46d58f571b5e33cc6d684c309fa13fc03f8da1035e0b342d483b880ff09dc26740759b5236b43238daf074600941f1867702660aec6d040278206245a012c6391b4636a46d684c300ea27cc1d58cf30c8e22144408daf100223540128da102663e0c3ac81af0cee369c64e8271008e43ac2b98041018a01fc2ec40259b5a130c1d5888111aa22c4442885910fa1f943238daf13e618e457484af0962140c1e084ff099e09c413c827312c62d3c78081c503b607fc01382e90216124401286eb101e36ac0d285b31192122c04a8ba689230eac43f88cf0ba6286434084910a721e2448344cf84ba1f8412d42bb8986243413b83ab13e613fc4c7888110b2235415d86ec826736ac6d18da91b5a133c6d380470f1e34c42b981331b61133e6d48dad1b4636ac00c8f831b4a133c64e81f305b634c431c813307c636c482c812711e22d3c7338003139633ca267cda31b5236b426781f304e2308c06b82db08e234c2267cda31b5236b42618dab099e369c00c8f831b4a18e41f181f3131e308c06b82db0fae34c40db813302c207fc6d88061080e245a267cdad098636ac4ac80471b6204cc69844c981621ab20dec0290b7105ae0b5838f070a282c14c82ad03790b4e0b083d305a60bbc175851681b7002400086df02c2036c26081ef00da36945a78d6b130e3cb40d944b381c236ba1dcc66b0d8a18cc46e435185ca3a82091c59d02450aee7ef8e5d06a21c7415d41d18c7207441dc42e180120b6a08ac7811519030e26482770cfe2214440880110b2235453580c3020b097412d86ed020a0b82069c11501a5125e2988eca87bf00241c143818092108a133c6d90c0107be0b0828d03de070c28b81c505f2282c18b83d304cd0de60008382865b00341c1430f807a003461142cb82920cb40a141378b26381a05dc01318760b2c4c880bb002630ec09b82cb000a006c028801b188607b47818647166e19ec62f42cb80360d4c1478287061e0b0c165836f82e60c92187c01b051e0a1c1a98211003605cc787822d064904de09b82e78422006a09bc00f002604dc61d421186a60b2c36c8e75112609ba0dfc01b03da06fa105cc63165e2f5c6258bf118d2040428482b4837f0b9c00d81bf001e18fc2598109092e0f7c0e0820b042217ec1a983810642070c17b830f12ee05fa187c37906de1ce2173c01b0c7e433a0dfc4b307be19ac00d903d061e081c4c090ef05ce08440df832489670f7c11684b2892f0f7c00d834d045a125c259c1d9059e230a1a6c63f1d5e08441a681c0892f07b400d43df8cd60ff400d43b985720a7427783b907be1a42238c161123e145c2ae84f10c1e186c2c48eed01d2056211fc6cd116e08fc8b48ee10f510bfe73388830986283211dc56b0c6a13341488a9304750436086849708e2006a086c10d05fe) (ReplayFast.packedGroup 6 0xd0c2c8858280c3036c030807b0006119401884d5013a119401380f5067a300a07ac16112b60b2c2c88385071205b410c409d89aa009c0b0893b028a16440b6809c81b7018403d80030062138426a84db00da009c0b085b9037a026c156802d0a2e0c9c2c88a5712b6231c19d84bf054218b4044c2f70ccd018603d803109b60584030862101360ab41ec406180f605ac00184650062138426a84db004e058408180370b220c9c054805d012e1f3424e8089127626540308aa90a2d02261b385e680f701ec044804b07050246074818d0406145a044c03109aa136c26f816100f6022416c8327013601b400a846509c2009c06d851702423b0c17b8e5913721b1c02e80910cd103ae7b1814481b7009c074893b013b0cf45308320811301b400a846509aa009c0b0809d042a160c2c884b7096a05b402e80bd11a202240c6893b06ce3d6a044c20d042a009c190832512760444044851705ee37047ad409d88ca009c3108ac302da0e242c8818f10d501ee00d800500f60d341098389158501ee00780050036119401884e109aa136c26f802702c20b64193807b013716e424f86208103006c013816100f7083c01b838707a608b42128ea68063247c1e682f5208e009c0b080310b7218840de807f093e24ec0a2884706ce16442c28389077a0c9c43789d900f63e5c2234031923e0f3417a802701360274005812f0012020476281bb0062199a04ec91f079a0bd40b0809d003606e450583d301b30ef40ec409d8136009c48f8343079a01b400a909701e200e43ea804b17f1026e8238027123e0d0c2c185850b220f3403681610002000c014811700ba0c9c4b5849d006e0ef4030893b06ce1ada030cd950d6d00de19082ca804f07d401b802700da01842ea8da680c3009c2cd811918e9009e01b81f503de05840138061013609c41418289052202746d381a50e3e03646bc8de51bfa38041928b5b098609340ee88c0813b009c0b0866f20ae10dc02e84a5005604d204dc02702c2145c04d866f086e017401484a4813707d401b82731b4d018600f85e31b4d009e0fa802700c20e141c7828902c60c4484080e904bd009e01b81f503de05840138da7034a1fa438f8d791bfe37946fe80ed04e63814138828305220c94700824d122e130c2034027804e1b4c1d980da804f009c48f8517019211c42ae860f0c3610d400080bd1529009e07a816105060a2401380eb00ee064402d805d064a093c1ae84030449009e04d802712b624ec2f7808904de1b6400c86ac804f0a24141809b004e0c5c192824d08220274077c64b003237da04ec0af21d6192c496409b81ea009c0fa8161013624ec0b1814506020c5c2ca80ef013a036c2388dad04e20a0c192824d082203e46dd90eb1b9503e66d48db11b46253445f891681b70584148891f01b6139c420805c81df05840a2858901ea000400480eb0a2e3a9c06482ef090d03ae49d831702c205140b18283064a093480880a3003a194404540c9923e455428b409b82c2032448f85170aba026c23884f100ee10d402e409b82c21b4c26680db0282026c02d40c985060a2414880eb079a03242dc862100ee10d427886110ab6156404480ef064a2b0c2ee802b0c9903be06485b901d60f341488621086a13c42ac855b05f5032607583cd05220a240f7821901360934125824f0b1217bc06484f081d707bc144828302c203a42e1807f0432026c1c4824b049e427c1658001010219a203fc0e902c216e40de807710de3a841c489ee804f05842b3895b028a0c4418b8061004e16e4310807f086a01dc04e80db05060a4419280a704a2095407583cd01d2238c75040eb89e2156c2ac866881b7247c28b826b0aba154a064c6ff0ab619a203fc0270b72188424f856712b60c44030831702c20514223860f0c32171c1e682e90575009e2b3895b062201840b08145201600dc0f781ff04320934208807f034a06a46ff8e051bca37f41388291004e380203fc56712b60c440f78219049a01fc48f85170aba0ecc420407f8ace256c188806101360a44264801100fd026e1ae895b062207bc10c824d082207fc0308161028a402c0fa809d013609c41488dad1b5236c46d580271b45026e28b826b0766026a04ec6d304ca11c2030c03703ea07bc0b0801f1b4e10c4030403783de02741fb80db0192069401b8ee102660c4428b8317064a0be436986d9192e247c07582190c420eb474640eb806e145c1fb80db1dc203240998311013a0c5c19282f90da61b6464b82068193027401b851702c21fa438f80c904d5036e04e80370a2e058436f8c530fd21c7c064c2ef0649027601b891f013a07d406d83f7006e03240d286d30a2e1b6464b824d123e0eb40b080eb00b6092c74640eb849a247c1cb85170aba0584014824904aa3a9c074814505fa1442064c03704d60fdc1cb8517013a07d40b080ef06f23a9a01bc3f702c20a0c14480f901921c7c19280370499032636e8265026500de1c480f9048a03241fb8161006e186430f861102261584075819d202208343ed824f088e0edc042862b0d6903ae30886191e3e3c4201bc2450192058401b814501d600040c58faa81d70a0c12280c907ee00dc0b0814501d603a40b0814512b63eac0ac8f5501b229ca075c5c31d9d00de12280c9006e3fec1fb8245019207d404e816107be)) (q (ReplayFast.packedGroup 6 0x3adc126824f031e2104001816100ce0c9c39880e90799019e30d849300ce00de0188027006d0186019803b81d2145a01bc5a10b0500ce016802b0742009c49d833d064211646118161028a167c18c402d801200b41a180010056009c0b080331276281450b8037072a047472f87d4806f058401981450002009c49d8a050b1600c401680370002187c0528fab00ba13c42498297010e022a01bc161006605140008027127628142c58a170b3e00ac1d0802d1d8a0d0c193803b135a205417b87d50ab2358a019c00102c200cc03080a88067064c018802d02c200cc01b82bb064e0e5405284f100ba0a5c249849d010e019e33886b4806f00cc01b802b0742009c000802d1d8a0d0c0b0861f007626b440a82f70faa156405480578d1e19a201dc02b004e058404e8627023a0db2019c193006200ac013802d068605842c185a100ee021402e90570806189c1278224805b0004015802702c2247c28b883f005a13b40048ea71c1e0e5c1c782190c76129c190893b00f6064c1a5402d801200040158031004e058404e8215005a01844ba402d923e009c0b0805d014a00b472f8077142e0c8449d402d82c2017448f8031107e13c42df8077028900ae018802702c200ac000802d12b605140c8818b140a10b4019820914163dbc1498517107e3aac7a284f100ee171c02e4033805a256c0b0802b028a064400080270316281418a842d006218848088e7300c20c9414980c8805b00cc0158001009600c40b0802d0076183c308859700ce18847398ebd038a09c400580091b4e36b47d58083098210e402b4067807617bc49d85970c2200cc0158001009600c401381610426083c1908387001600246d38fab1d4e1304138829d1b5a015e6d4832d1b5500ee015800102c200ec30c85bf00123eaa01dc0570c4200ac01d80a3005a00cc01885a1064e20fc14987d1073e282a02bc02b0076028c0168033000200c42e08ebd19a216842b890db07f100ee0168033005600040b0805b00ba084c2e080f5088d00b601580010062058430d861f072a029402e800909263eac01684f10a2e3aac15c40338056058401d8595006610ac0834033807616240198327053220fa01dc02b004e05840a28103006f02144254033805616241939101005620fc2cf803105260074201802d014601e403b8325139e24ea016c16100b600ac1498a0b03220ef4045402b8062009c0b08081005600b402d805d0426083c2c185c1006e111c01985951e8221040648117037200ec1e640378b82184c21585a080670584016805d004e00ac02d820f0b06170410482130102111c2ca8841017e00cc08980910a2e24ec18680fc80670584016805d0102016c10980270056083c2c185c1088e00cc00a8037070e0f4c75381b901b100ce0b0802d00ba009c015805b041e160c2ca884100620074008904b0aad00b601580810062009c0b0802d093e015c73981030b82032414c808f0066001c0088066811f00b401580270206170402b849f010200c449f8447216e04241e681bd1669020e03090b71f5500ce01680571ce6127c01580810062009c0b08471053200cc007800500cf00dc1c480b2806700b4013802b00ae39cc040803108e20a642c18403003a00cc00187f310e500ce01680571b8e0052016c02b0062009c310824d041e160c01680b30c36184c49985a0805b009c0158621041e160c040803102c2001c00180051e8200a401b82d3079a145c04184f10ab615b40dd893f005a1ce41b38066805b1b841c984050c6100ae0b0808f00660174015802c8067023c00181610066183c2e081588067029c1048213011e05847a08081006203241498a0b0fa20ef44ad893b108a025c01985c5088d00b6053808f000605847a08081006200a401683cd0a2e020c278855b0376199a053c08f000605842dc8621013606f40fb802b014e0f340e087d10106211475e408f8102058404780db0c32187c80280f902b2167c2238213021209042dc40f982c203e410b85b91a7a21ba06dc08f02c2036c07c82170c42026c19385c70b820f3403f814481f30444149851681b7020401881611f5605642df84f1053a0ae428b82f91d4d023e040803102c2183c3088597028a063c2fc8fab109613c45bf82d88103058432285710102036c21f80f50c22165c4ad81450636063c1a885170526282c192808f030903d60b080f51cbe0c9c1e6811302e103d621d805d09460c2206dc6450ae221dc2f0831b12b6162c2cb83eb076e1ba41da40818c8a15c40138583010211742ca81c8810313e4025808102e2003c1c14081804e19142b8803102660c841c48ac3009613bc1c1800f010102a603b805c8107183c2df815880f700c44ad893b0b7e2822030c6190b8e3eaa01dc0570dfe00ea018c02702c200c441d859b03f223f44ad814500020d945024031804e058401884db09aa138403080010012069c02d805d00f6064c0b6808312b60cf42c1809d063a1e1a041c1610062136c26a8061034e017403d8193064e12740b681910106016c0058009000213842ce84b7096a009c1698161013a282c149851705ca383c3158dc10d6502765338a7080f7058401884db09aa01840d3805d00120004013893b13ae051417e808b06c62812030c03109aa136c013816108ca01ec06d806100ba00a40548517064e) (q (ReplayFast.packedGroup 6 0x114053403380a2008c1d0803300da175c51d8df88067192c01183a10bae0c0a011c063006601b406480231ad635dc05888788047018c06481170222034c08e806d004613246d240238c9633cc64e88bd1b56104c55f8001169e0f5486681010c8e21f46d787e504ce08fc3f690cb00460a2c0ff81db011a095a088c9d300da0442064c06313a601b4089811d00c600cc08c80c900da053c0ab8da519fa32a413a8159911e011440b8c3a82af053c3258c9d04ea403c67986d10dc601b4501839d1b56104c55f8001169e2fe48668307110a13043f5414f9b4204d6036896881931b441ce81171f16164401c84e1056e1b440368635046614dc2aa80c902ae1c22031c3a10067190c0258117006604d46794033805e190c0258117006604d464e40338c86045c0318033026b2b4c09a4033809601b46d28db10066167418e830280c7018c025811d00da36940a0c04502dd018e3a886430096047436889d300da05046d18041174e0e740d68dab070a104c6e88abf00022d3c1ea90cd0c8e21f46d787e50e8a018c86581db094105063a88117026b11b436889d300da04d40a08c3309761644157874d0a6d05060f68643000a274c03684d309421c04675413583da190c09a411d80da047432180a715a611b451781ed026b1e9c1838559224d04ce058889c823b01b46f883a100fd045e08b811d009604cc00588088267045c08e804b001634c208ec91d0da203d408b86430096369c61e8d4519fe2b4c0bc8005091e0a9c0178e0516b6046c6eb8cab061604044ae4117823a045c00d881f0c962022097c6491baa02c46fc411d823a207a090c06d1ba904760368478822f002c08b881e823301b44da41179012011c0d941138d5e368a088cda301622452085c06d1b49041e036810d1895040e186823c81fb295c291886c81f3184c30f85f681eb42a44d784be81d319147db40db93d2369a06cc2010355032636884d30e1e155425d402983d600a205fc7d714c500b6208802c80a7035402940bd895a074205dc39702e502a671483a0814f012c6d3409d821a02ea04dc00b05cd025e31982d681230d74067404f809e0cda047c361060502263238f871b5d02162d68dae8107389c13a8cce81030e5c1c7821d21b501fe3258da680f707f40c1838907ad01e6687806d1a1501a647589be80cf18bc3158397057e1d2c135873513060df202ec00b08ed00ee1c3839704620f5a019c05d006600ea030c04b1ae50176076804b0c6619b41ee8ec700d1015e007800b12ee0b2c0ce860f02ed00ee01d86470c2e36ba01dc05700ba00ec009800d157a369a02ec0190075015e01d801314ca369c30b87748077369400581be806f089c22f866280670e8433683fc8063157c6c9402da202308a015cf771b5900a68778662804f36946d18b4f19e6253c6d4401d804e00b42dc809b006600740148517006e06f449d8849016600ac1c3807a805700a40168517037a16e40b080370136009c019893b109202cc0048a0480530074019802d013618842dc80270076170419385ef12760b8c4238389005206f403d80b28053009c019802d003a188401d809b0b820c9c2f7893b00560b8c19d82a1079a165427784470df20c1200ec033005a18840158031004e1864308883f007624fc218801d005224ec02e83cd09ce048402b8d6f15850176014893b005a017441f4029803a00cc016883f0b7200ac01382e30676211c150838909ce2b0c01483cc803b20fc00e803b8066009c4ad833b0b05007641f8031004e00b401986210b72007449f84030e8601e44e78846806700ac1d0802d0136188401985c10b2e0c9c41f803b0002058480889830b3e018422380670dfe156c6b140678056009c016809b0c4200cc2e08597064e167c0308447102a00ec41f810b0fa9018601d80330b2e00b404d802b004e002472f8743023a0c543ea403b80560e84019859f007500ce0b08145006e256c18a802d00660184015802d0c4200dc01384ef075e0eb415082f3011100de016809b0c4216e448f8517107e171c0de83270326063c05983971d4100ce0b08145005a00cc01b8061879a017617a807e806f256c18d831502c20514016809b0c4216e401580270b8e00dc19282a104aa139c2da8327088e17e44254037805a18842e38031072e0a5c56184f10c2235ba019c161028a00b403b85b8805b009c01683850066256c18d8582806700ac01683850712086401985ef0bd617b449d8363006e1a3c35b4037805a00cc2f485ed0c22184c015816107a60e1c013805d006e0184033851700f600a4802407b80023c9a033cec30e021ce435683a117f101860b080608067058401986190c3616fc2e08061879a017401481611f5600248024037801a001c8024033806600ac01683850712086401b831b0cda24ec0c8837306b6015c367910480af0e1c1c2802b0062009c15080c8806700ac0168385071208641c3802702c20b4421b90570b12165402e80bd093200a419383cd0a2e139c761402d804e0584016803305960cf41908a3f005a00ac1d0802702c200cc165833d064200ee22c8382806700b4001803300ae266c01d4057800600ac0168031074205840308ec500ce0e5c08882f7052e08641e6835b0e6213c430f855900ae4012033c02b07420184019802d029e009c0b082a1064a) (ReplayFast.packedGroup 6 0x26c029840b0822376c1f38dd28137026c3238116813700bc0198dde80f70e8402e80650c623c3c227822d0d4600a4043406580660e8402b800f06bd015e36880fb00c500ce01d806d0dbe026c00780c705860af4032823900660e841e3800b000a075c0ea83250256028403d80a904c2015c50581851ae218ac07c8577088e164402f89e7015502a604d800f00ca0e8406386df03ae0af400280a100f6002c09582c3078e0c940ea823900660e6c44480a91e0618ac12789250aed01ee0368543051a226c06680d10c5604fc26a80b51db901961d0806500160432032c065091e035400780c705860af41cd80e50e36026c2ff833301d601ec19240e5800a0cfc07240eb81aa0e6c06382c3072208a419180a90ce2201a06ac0c705860af404d8287051e0dba063c00b1e46314c44b801a817300ec6d58da3007e2e9a01bc1ed000a18e401b40918b361f0a03fc09b001e00bc6e9403f80fe024401f864701720e840208639018e3e1c07840c780d6375a05cc64b007e34c42cd8380812301fc048859b0c9601040368a2f0136369a048c03f017101fe01f807f012202e63238d4d013625c2048c07f007e34fc01788cb144d01fe03f8c751ea602443238049001207a2048c02f114101fe02080eb0c8e02e426d807f01ea380c6ef80d5107600bc0638e1902b6024207ac8cb005e106c6eb407f8c8e01241d186df01ea044404d823900fd044603685451c0503d646582391c0502e632380490172002446581e88173107426083ab1102235444287d701d60e8c01780b901ea24c205cc6e3138a26f476e84290aee37142e385cb017103d61ae8dd68173130401d83130136088407a87810dde25e44e0864b0172327207acdb11c0a32d402589c7012103ae01f80eb1a9601040f08e0081d7010407584e1083a13040ba8cab0066018c6eb8d7904ea23fa078cd4d0b36380a075c0eb01ea30cc01d80410c6a03c4183876b1eed03c6368806d01e103d603680eb0da2010431a8ac101e318c43398a2e81d700fc6a580eb1ea628b2075c59b00823802061c00b091d02866e68ea081130ddc061403b917a00ea042c06d016101ee19e80a880770224042803b0096042a01dc085024200bc004846d014220d400b80891ef218cc362803b00f61a22050c08501120484017806d106a000c3828b52810b028403580a101d601c4067804b0c7e0212050c0eb00c2022419780eb00c202240508d6c8113022436886d706ea0e82075c64b03620e8408840858c8e0212069c06d04fd02b65348d3e815709240558eea80e30024017406b801e00be03883a100d600bc31c81ed089e44bc3ec818107160612011c3ef004500be017864700e20e84035844f001602b43178c4500860d646a683b3084d02b603880ad0016297c059c359188902b602e8070810302046b88f03219e1ebc77e8389200d028631f85ac81133b7c1d0406b80d601c4017803d01120284323813881431b5c00580ad02fd022607881e280d701c4017806b074101ce0f68483089e3c0c1fa90090f5d01ae31c8647177a44bc005867312f62e0202cc00b0ce6078a017c06d01122ecc08c811300e2034c12c806d06ee002c41d806b00b2007401787c3054e1e8c039806d1bea30ec6fd8d43099637da039c0f5032e26bc0754059823202842428119014201c4089800b00d60964002805310760ddc069806d0856378c5ac8df5187637ec654810100b20c0442480b300e6051c6fb4073800a1b4419a87c502360d8c1b2840100e50166215859b01aa05240a5805902ce066c86d81c5064e0a8c2698c32814301c4005846280d700142c08695034612e2029c0530862054403583090142128c24a848d214d0466038811780da05046f84113874201c2078c00b00e102260368071007a05ba038c0d300da01c404482b101e2044c1ff811700da0ac408c89ff0aa237da08cc06d1fbe1ab442880e1021e3e1c04988cd1bc6416453f411780da012c08b8df71f522b24319829e822f01b431a85508227012c11140f18c960222061c7c9019d0226038810b0112030c6b58ba701e219cc0888dab11f636b4323815b1b5e44b46d14111873a1b5c18140c382160444038408981860004038810b05b634c406a8088818701c4085811100da00546b58113169e01c408580c30f3e01c2061c64702ea36b46d180c31939044e038810b0c8e12ca088c647030e36ba075c5f9081d01c6038806d1b4a01b40258d7701a637c40118df704ee0562038c64b00e20de45a740718046034c03f80eb009636b40888da300e2327408980471a6101c6322804b00e20c0a089c2790202045c0898dae822f143c15a411383be108a088c0d300fe03ac0258dad07aa01045d3856505be36ac4048fc31a62221400e8801193a09e453640eb8232192c6d686470a32011c6d78d31003a327406181df1b45034e0758cff01a6192c67980d3074219cc32383611a0d03ee3218a5e81ef369c078c83b1b6103ae075804500162faa075c0eb009633ca075c0d3074227c2069c06d19f9031e41d859b15ce034c7bd914b01d6272419384b90336052c0a288490206031c2c340eb8b36107a069c01d0b3618bc33784bd097e03ec07880f7048e03aa064c6350a3a1b444e9806d0a561d143a982330e6e0bb40fe83910a16374438540638046012c004800f1846)))) (q (q (ReplayFast.packedGroup 6 0xe8400e841901b500d600d801d0c8a15c41b481cf0d7e00d43078051001630c40f68013089e003c1f6829d051a3ee402980570d1214d411687c11e1e3ac41b5805f03ce1b842fe86a11fc1017e3e08eb90bd61dda02bc2cf0715014e73680cb1f09014632280350c1e073c00e801f017a36b41c680531b62015c22d805080af007c05e8645006a18441b4801d0e9e015c3128a211011015e0c48645006a18441b485710d7e0e2400e800d00ae3ce2029c01f003a110c6d380531239015e1f08011203e125c7468ea11d8a21c40664035928e00d472f8fc880a70da432285710d7e251c33887bb045e1ae423d80350882177a028ca2100360a9c0f385751b4234c46d5830b0229013605b83f7004600741a7801f003a0fdc026828d1862108a026c01f003a0142019c04d007e00cc011805305223f0432486d300ae38641ce823e80af1924369804b060a0a4400e844b00ae08fc70840578ae61334148801d040a104c260821b0da618d411f87111b022ef42b782011495014e3258340809b00fc0258033004601346538c91132e03b465a8205195e19243738cb2809b00741a7804d0096130c0208ba301da2efc10287f705e100fe01f8ca70072368a01fc033004600fc64e83a1018632c40298cb50ae601043c78b8b195e084c227405381860e841a98ecd08423f6c1b7403f803a00fc028c3a10a3100fe00e828d00a230c45d384150036009401dc0751b4900ce00d8cad006636a401cc02f074100ce00d8de71bfa008c656801d176e10540258d7b01da192470586d9073a1fa4703821b0896147c3f681370f4a2932017c28d1861008e01783a103da084488c8cb30c8e008a017c81f13d2369c3258df1001a1022011c0131951006e019864b004601b461d806d00661ab400d8121010a00ca00dc01b00da0ffc01980570046116401f8259005e017c46585670072378c4e98df70f0200f42cc8bb303be1f0a01cc02f00be006c03682590066008c22c803f036200ec01e8bb3007232a413a806100a637da030c02f00be425c26088cb0ace096400d806d07fe015c011803308b200fc3c084d90b3202446f84039805e017c84b84c10a56006c03683ff00ae00fc01c8df704ee13640708df080bf01b4356803280af00ec0368df50c9600ca029c3f3019100ce019801b00a619cc011894510a9014e00d8023070500fe01180cf0036008c0258c23063219cc036801b0096023c6d2402380da00fc02589a3007e192c01d802300da00fc0258ac9068e03b4029821b00ae378c4e9801f1bee32a43c0827b0d5a1e8405882a5146d015e0368023176600fc1a3805300ae37dc0ad812e80af008c0ba80d280a700fc036803b046900fe00d803b1b56006c029803f1b4e043c019403f803600fc6b58023174e014c4e98dad082e015c6d880d9006609ec36b853b1939015e19480538046014a01fc071007d014e00d806d0172369201fc033004600fc322801b1f0e108a01fc01b1b46006c0298da7220200ec011835d0b02114424f849d0b36163441d84750ce6015c02f803f1b69017e094819880af006c02981871b4d014e00d80230a3100fe00d8ba9007e0482011c02300da1ab4011803380360252011c01b0dae008c1fb835d2202043c49980e107de159c2c08411033e13041e587ad00a6015c6d680f700360024019802f075636ca02bc02300a60fbc070810f000201c403040538dae008c1ae858107de03840878933033e0f2c3d684c1220210442b383f700da02c400d8dad01ee00cc1d58da28067006c01d887f12121d6c3c08daa8047006c011804b001200bc01986451b42017c4aa801b00460024017804b006636843228629050e31ac36b80e9076203f416380dc8067008c004802f0036012c6d080530066008c031803b18d6282c02b832501ba08ac051901109f605a42238493046e15da02bc2870c7218a2029c023001200743ac80528067008c004802f0036012c6d082670036015c69840238046006c00480731b4e01e401983b113d100ce02f80330d79017e28d84d1215d00ce36b803b08d202941ca843b00be057c115824f0116066409d86b7027a1452011c0230065018609080611bba32942de8dd2804700ec00480230246000400e801b00e636b46d8810b1ad636ac64e8b4f024e368a03cc02f00363682039c02f010a04d2019c00900a600cc40f405780362022029c02f015900ce00d806d0162202200dc00b001e00bc019807b0016014c007805700661b5c011801d00ca006a035c391041e059c43740658c7207b481e87d91521015e005805700ca014c007802f0066021c03f40658036014c3228f8703c5015e007802f0066015a029c033001601cc029806b00af01b45e0803d020d014e0398033074207b4005863915a6015c05d803b00da12a400790cf0386019401780791ba2014c7878e251c46388408383a5003a040c3c0836b1aa21f0c1ed407380660e8431c81ed001601cc00781c3005e014c04dc01d00f7057461b4073801601ec03e80330742003c039407b806601ac50e83a30c8e01ea043c03b175e00fc6ed407b807638c401f8e1c80cb08a411683a10076070486781c31dfa0e94029c00f00a5017686d82a280a70194005803307420174002802f00f618bc02b8fbf00763c3c227822d03fe1ebc04382f7005216bc35d86a907a2) (ReplayFast.packedGroup 6 0x7419282a90d92028c3a280690e82198c1d681c6806b0a1c35f402d8006192c00e8c9d0036000c3258da90006192c6d1802d00020f5426283a9110222c446a84af09fa000c32583bb17f2368416681af0db209c439b873d0e8a1bb46d6402d8006192c67980030c9600d4016802f8006192c00e8c9c805b0004001864b0cae368a014d0cf03860194151821f089243bc17586a7055e1ce2011c3a103da18e40e190cf06a6098c017400380360e840f680010c8e0eec00e80030046377c7058cb3001602740228a2f0ce627341ba80bb0052009e6b88f0314421eba011c01b00060e840f68001003a08440078025194a376467c8ddd0cae065423f8dd28007007412c83a10002191c1dd800300460094659800b188a01140218a2f1a9a19cc1d98027005307946f64027813e2772012c3a103da003c0e982c1059e30c414d82d5089d008e00d83a103da382c0aa81d30d9217ec14d8c308007006c1d086390002005c323801d0006382c656800f0c2a3404080801b074207b40058c3f0c7206c442d854f01fe01ac20c808909ee168c09b87a503863eec4be4003800200740118003004a009c6f5800f04f2065467d402780020e8433983bb1312195c586885908c200dc3548f0f001e0aac585402584b2002c1d0863903da000400b8647077600740f1854700d6003c0e182a3089243bc01482eb055e1a9c39c80b28007006c00e8001004609641d0863903da005c6b88f030006002c00790cf04e23efc42c82a304ba0e1c22490ef00520c0410386a30f5e24442a3843f05960d240da40239962002c0078bd1190a011401e867b19562e2c20c8ca680070e8431c81ed0c8e00746b88f030016003c86782a3089243bc01482eb1d1a081c35486a30d4e20941e88911000613f428387391a0d000e45a888d20020f1470084551885000632583bb003a008c5fc8b4f0002308c00d8c9d1b52010c18c80d71a6219cc78b893300060ecc7bb8da319e636b463080250a5226ac20883d11156103442688cd0ace16246d883270e921c5c6d58917095609c44b183e28047191c1d08005004608445b14023874218e400281ed0c8e0074011802716c62cec0058615001e2ca45b28b3f008a2d6c0be8b61135622ac01e88cd1642209c0848b5e804f006c0028b5c804700145aa401d8036008c0168027003a0e84618836904e20a6414e800b03c600bc155825b10ae01645ef82ff0a9e30fa016c01d004600b4005807c805f0e840298f0e804f00b401380391ba5009e013802f1baa00e601c8022805f008c1d0802f0046015c0058023074230c414e801d067201440248bde80a3006c2a78c4e8093012433d8b54803b017c01183a118620a74005800f003a0124013806100a2006c1598d47168219ec6a54061803a017c0168d4080bf008c005802d10d2008c02f801d001e002c03080e70565018600d8023003a002c432405f80460e840058c31051a026a02bc00f004501460288c0680a708b41e14049800a008a013c0130047009c00c8027016e012402b80228093009c029804904d1014e01383bb00a60cc45d7801d13d1014e0138053103e015e00e826880a7009c237805301ce010c008882880a700b4013832b005a009c1a7801d01c500ae4478842804f00ac01382dc807f012c6bb40278056192c0168de30056192c0298df7007e009c015864b1baa130c13b80570f220ffa02bc051187607cc40f801d04fd014601e80511a85014e029802b007e192432580271baa37e401686cd0d5e1b8c0ff80ed0c96012c6fd89ff0e8a04c46f88057159200741aa4057826237c42b9802d0f961c5c208849b07a242e404b83a7098200744408a811a85014e015864b005a378c015864b004e375401f802b0c961ab40298df106ae007412140538ce63ddc0778277017e06da01fc02b00361d72015c02b006b006c6d4402b805a368c01a8049007a108c6118bf90ce607cc0154035804e36845d3801b1b5200b400e8d3105c20a52013c02d004e00d46d380b7007d00d605b802d004e192c6f180331be1009e01386ad17f2009e0588da50eb200d4058802d00ae017c029856b047636b426183e3009226745a7801b07aa250413881af004d017e0168da280af02c40168da3003602c45d3823b003a0094698841122020b6a029c01b016236a201ac03500a602c400086490c96158a029c0350c92192c00080b1100631a400e83c880a300745d94035803600040168c231b4a2fe46d1856b047636ac012841d174e0074219402d805a001400f80351b4a001c0164035805a0624016801f0a1a007c01a802d000a01444ce83f10d223fec275821b0c6e0eec5fc8dab0c2a36b46d887a30f0229241df83c114a206845294051805a007c0028f3d085e0de2016c02d074201441a681f100de08b404c4051805a0e8401a8c310532113c77e8f0f03da003c02886450f5e093c331872500b23f82028c3a10c8a3c0c1468080805b007c01a802d009b035c611402d8036014400f8035005a01341f1812506d218dc29e861100123a84239860f0ce60ecc3de80df0d72091c0b282991d4d01460268019003e2fe2026c035003e108a016c01f005a00d45d3402d8c6e00d400f830f1b4a191c6d786150af636c46d6804d1b4209dc21180f31b5600f401680d8809b007c1d18f83009a369a01ac01f006a)) (q (ReplayFast.packedGroup 6 0x6c41d08003000200140068007015e03fc61f40078036001c0d883a1000619240008005003e03b431b8399203e09f479c84110882130400b84f50b6e412c22986a106fe39dc701400783620e84007800700020024002800b002233ec2a580148017008c0024007801e06c41d0800700160074000800901260054652400b800e00746534007803606c41d08003001e002c07680b7004237bc0008009000a374c19586d90ae60e746f484ab1bd60a144e6800716ae15240ee83d107ca432c39687e504e2262a010c1b10742000400280090042008e22683308043003c000800500320052007c01b03620e84011801b001e002c6f38021004a06c41d080031bfa1b640008005073a381c209800716ba077408084451c120a147ba817b02a61522012c01b003a32b2011c0091bb1003e00d800f1a01008600d81b1074202bc001400b803606c41d08003140e0084005801503620e8401180091bbd008e0d883a10c92000a010c1b10742245400140178da63d940d885cd001a005c0d883a10912000a00bc1b10742000c3248e03036200042e68004802b0e8c00b801d0029005e00b81b10742000c55081b10742000c2628017004233fc0008005001a30f4021881f0db20e740038b5b03ba04043c58e01050a273418f823e804300440d883a10006005c0998004802f005c007c1b10742000c325800e802f06c41d080030c96001400b80451051005e1d18033098a06c41d080030c9600140208649002e23947b98f19082201141fd88ad115620e43f287f900422ee408f8a470a410086262800700420034594402183620e8400181dd02023fdc01080c103fe02342f2401783620e84001864b079e001200accab0066329a007c0110009002e00c8001000b003c00283a11b490016002804b1b4a00546f8800b008a027200ac0050096369431c802314bd00160028dd4801f04bc002c01b002e00241d08639000a185401581ed001e0964012800b000200746f18d711e06433c03282a31f7e087c1c3844921de0b0436286a706421b0c10e80270e72151c8b38014802f00140158009074207b40078259004a18e400e83a3005100160048013003600241d081ed0016001431c82590002007400b8f0307ea003c1388081041628840e54017803600241d081ed0c72005c000800f038609c46fc8df31bc633f42628b1c8057004c00440178012004c00e8001195100260008017003a32a4017802b1cce1ffc018802d04ea002400180ed0002005c01a83451c8a19cc7bb87df1c960dec263812d13f6106407980c51ac2159c5e58e47029a1e5c0a44035805e23cc0158e670ffe002400b8003006a00043568df713fe05f46f8402f805a000c3eb802e805700b4001883910ae00aa01ac031005a09d40018649098e2b744fd87fd018a1bb4377856900aa1d5c47c860b1d0e013a018c01b002e00040018009015e38fa004c01b0002005c6f98001003a005c654802d0006002445588b5106200be42c802b8056255a004c2590002005c00e8003009600bc3298045006215cc0168af71e3211f42608e3718863fec0048b71111e346a017c001002e00bc1ff40318006005c0008346805f000c00b802f003a00042b986ad1bc632a43a288e5227e0a046fa402f8006005c000801d005a0fdc07686410d5a32a4366874504fe251c03484c1142a3c642f98a2b116900b60008017007e000a00bc0030096157c0018017005a14b44338003002e00b42968007005e00443ba84c1003a265c6428b3b114e223a017c003002200b4003800d0062011401740318006005c0168045005a1dd4076801d04b214b42d58be320de0814657402d8022094c00c8007005a33fc13a857e805b0074655402b839a237a00bc01b0006012c12c8001003a005c29680310032001c041801116ea223c68e40178006005c016801900960074660800716ce362413a802a805b003400180190096033c0038259003a004401685cd19fe2d6c4478277109d00b6324801d19a634844b08b76802f000c0258259003a001c1298775002e003400885cd005a01142d5802f803a2f344478b22805b094c07683990ae6012c3ba85cd001a0f840038275008a310c26389590f26076c0ee89811665005e001801d04a6004467d801704ea329a00bc007111e01140068b2c802b006c322814902d2059c0da834900ba3b2a001c03b0003006c00e83bb0c9600040018015005a369c6d48bf9193a005c6d186370c2a36c42b98423157e251c0048cf30202141c358905d055622ac3fc87fd1b5a1d1436681fb00d1005e00d80010c9600740018c9d07762fe46d4802d1b4e0f542628017075236b4440874511623c6425788951b6100b6001864b07762fe400d8673002a000c000864b003a3ddc6d68da9193a09e40ca8cf3002e368c20c80090099005e000801504f2065426386470c96262433f880110b222043fe88d50209005600a80030c960f7c0168017002a000c32586371f0610640048456802b000c3258da1002a005e32580030605005600d802f005a18dc0018001002e192c73b86d91b5233cc74a8f83148e36c46d38573006a011c55f86b1002a34c4155831104ce0b14033803704d500d6001864b0845005636c826f058e09b485980030002005c1dd8035103e005401b81670686050c03b805a806f18dc0018001002e) (q (ReplayFast.packedGroup 1 0x24001800707c600040028013014d002600380010e5e0012003c001000a094c001c001000a0dc40d883a100020024002800d00060fa419840038036) (ReplayFast.packedGroup 0 0x80050032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34078 : (runProg 6 (evenMask 217) (s34078,get4 s34078 0) p34078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h85 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34078 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3420,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨Z1900,(R (R Z7070 u21 21) u85 85),Z1900,Z1900⟩,⟨(R u48 Z2457 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z336,Z3637,Z336,Z336⟩,⟨Z1335,Z5720,Z1335,Z1335⟩,⟨(R u48 Z2032 48),Z7171,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,⟨Z1466,(R (R Z6461 u21 21) u85 85),Z1466,Z1466⟩,⟨Z2192,(R (R Z7336 u21 21) u85 85),Z2192,Z2192⟩,Z2988⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨(R u32 Z1640 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2326,(R (R Z7510 u21 21) u85 85),Z2326,Z2326⟩,Z3163⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3456,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1147,Z5423,Z1147,Z1147⟩,⟨Z1948,Z7094,Z1948,Z1948⟩,⟨(R u112 Z2482 112),Z7700,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z379,Z3677,Z379,Z379⟩,⟨Z1355,Z6034,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z7220,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u119 Z2816 119)⟩,⟨⟨Z617,Z3882,Z617,Z617⟩,⟨(R Z1514 u85 85),(R (R Z6719 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2226,Z7375,Z2226,Z2226⟩,Z3026⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5103,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z6936,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2342,(R (R Z7567 u21 21) u85 85),Z2342,Z2342⟩,Z3203⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3510,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1221 32),Z5467,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1968,(R (R Z7113 u21 21) u85 85),Z1968,Z1968⟩,⟨(R u113 Z2556 113),Z7773,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3724,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1395,Z6134,Z1395,Z1395⟩,⟨Z2136,Z7249,Z2136,Z2136⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨Z660,Z4803,Z660,Z660⟩,⟨(R u96 Z1549 96),(R (R Z6781 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),(R (R Z7424 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3077 u52 52)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5163,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u51 Z1773 51),Z6983,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2376 112),Z7597,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u119 Z3257 119)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3572,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1281,Z5570,Z1281,Z1281⟩,⟨(R u119 Z2006 119),Z7137,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u116 (R Z2675 u115 115) 116)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3827,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z6315,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,Z7307,Z2172,Z2172⟩,Z2942⟩,⟨⟨Z702,Z4930,Z702,Z702⟩,⟨(R u96 Z1599 96),(R (R Z6826 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z7460,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z1003,Z5240,Z1003,Z1003⟩,⟨(R u116 Z1847 116),Z7051,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2408 48),(R (R Z7642 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3428,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1133,Z5298,Z1133,Z1133⟩,⟨(R (R Z1919 u69 69) u97 97),Z7077,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u48 Z2462 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z346,Z3647,Z346,Z346⟩,⟨Z1339,Z5743,Z1339,Z1339⟩,⟨(R u48 Z2041 48),(R (R Z7190 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2771⟩,⟨⟨Z586,Z3869,Z586,Z586⟩,⟨Z1482,(R (R Z6466 u21 21) u85 85),Z1482,Z1482⟩,⟨Z2205,(R (R Z7342 u21 21) u85 85),Z2205,Z2205⟩,Z2993⟩,⟨⟨Z749,Z5063,Z749,Z749⟩,⟨(R u96 Z1645 96),Z6902,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2330,Z7523,Z2330,Z2330⟩,Z3175⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3463,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u119 Z1181 119),Z5434,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1953,Z7098,Z1953,Z1953⟩,⟨(R u112 Z2487 112),Z7707,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z392,Z3688,Z392,Z392⟩,⟨Z1359,Z6062,Z1359,Z1359⟩,⟨Z2083,(R (R Z7229 u21 21) u85 85),Z2083,Z2083⟩,(R u119 Z2823 119)⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,⟨Z1519,(R (R Z6736 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2230,(R (R Z7399 u21 21) u85 85),Z2230,Z2230⟩,Z3032⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6960,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2346,(R (R Z7571 u21 21) u85 85),Z2346,Z2346⟩,Z3208⟩⟩,⟨⟨⟨Z247,Z3531,Z247,Z247⟩,⟨(R u96 Z1235 96),Z5471,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,Z7118,Z1972,Z1972⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7794,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z501,Z3758,Z501,Z501⟩,⟨Z1400,Z6175,Z1400,Z1400⟩,⟨Z2156,Z7260,Z2156,Z2156⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4810,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z6791,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R (R Z7429 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u116 Z3086 116)⟩,⟨⟨Z941,Z5184,Z941,Z941⟩,⟨(R u67 Z1798 67),Z7007,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2386 112),Z7611,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u5 Z304 5),Z3596,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R Z1302 u81 81),Z5610,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u119 Z2013 119),Z7143,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u116 (R Z2679 u115 115) 116)⟩,⟨⟨(R u67 Z543 67),Z3832,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1432 32),(R (R Z6403 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z7312,Z2179,Z2179⟩,Z2965⟩,⟨⟨Z706,Z4959,Z706,Z706⟩,⟨(R u96 Z1603 96),Z6845,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2301,Z7486,Z2301,Z2301⟩,Z3137⟩,⟨⟨Z1016,Z5258,Z1016,Z1016⟩,⟨(R u116 Z1856 116),Z7055,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2428 112),(R (R Z7647 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3436,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1139,Z5305,Z1139,Z1139⟩,⟨Z1924,(R (R Z7083 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u112 Z2473 112),(R (R Z7680 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z356,Z3654,Z356,Z356⟩,⟨Z1343,Z5841,Z1343,Z1343⟩,⟨(R u48 Z2050 48),(R (R Z7203 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2777⟩,⟨⟨Z594,Z3874,Z594,Z594⟩,⟨Z1498,(R (R Z6488 u21 21) u85 85),Z1498,Z1498⟩,⟨Z2210,Z7354,Z2210,Z2210⟩,Z2997⟩,⟨⟨Z764,Z5067,Z764,Z764⟩,⟨(R u96 Z1649 96),Z6910,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,Z7531,Z2334,Z2334⟩,Z3182⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3488,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1195 u85 85),Z5438,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1957,Z7104,Z1957,Z1957⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7725,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z403,Z3703,Z403,Z403⟩,⟨Z1374,Z6094,Z1374,Z1374⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7235 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨(R u5 Z632 5),Z4744,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1523 32),Z6740,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,(R (R Z7411 u21 21) u85 85),Z2237,Z2237⟩,Z3044⟩,⟨⟨Z883,Z5142,Z883,Z883⟩,⟨(R Z1759 u97 97),(R (R Z6972 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2350 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3234⟩⟩,⟨⟨⟨Z261,Z3553,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5486,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1976,Z7123,Z1976,Z1976⟩,⟨(R u116 Z2667 116),Z7816,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3762,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1406,(R (R Z6245 u21 21) u85 85),Z1406,Z1406⟩,⟨Z2164,Z7269,Z2164,Z2164⟩,(R u113 Z2927 113)⟩,⟨⟨Z677,Z4854,Z677,Z677⟩,⟨(R u32 Z1573 32),Z6808,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),Z7435,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3105⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨Z1818,(R (R Z7041 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u112 Z2390 112),Z7617,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3616,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1307,Z5625,Z1307,Z1307⟩,⟨(R u119 Z2017 119),Z7150,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R u67 Z547 67),Z3848,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1446 96),(R (R Z6449 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,Z7319,Z2183,Z2183⟩,Z2973⟩,⟨⟨Z719,Z4985,Z719,Z719⟩,⟨(R u96 Z1607 96),Z6853,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2311,Z7499,Z2311,Z2311⟩,Z3147⟩,⟨⟨(R u116 Z1024 116),Z5262,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1860 116),Z7059,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2432 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨Z158,Z3451,Z158,Z158⟩,⟨(R Z1143 u85 85),Z5342,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1936,Z7088,Z1936,Z1936⟩,⟨(R u112 Z2477 112),(R (R Z7687 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z374,Z3661,Z374,Z374⟩,⟨Z1350,Z5963,Z1350,Z1350⟩,⟨(R u112 Z2065 112),Z7212,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2782⟩,⟨⟨Z612,Z3878,Z612,Z612⟩,⟨Z1505,Z6569,Z1505,Z1505⟩,⟨Z2217,Z7365,Z2217,Z2217⟩,Z3005⟩,⟨⟨Z773,Z5071,Z773,Z773⟩,⟨(R u96 Z1653 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2338,Z7538,Z2338,Z2338⟩,Z3193⟩⟩,⟨⟨⟨Z187,Z3495,Z187,Z187⟩,⟨(R u32 Z1212 32),Z5442,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1962,(R (R Z7108 u21 21) u85 85),Z1962,Z1962⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7740,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z471,Z3710,Z471,Z471⟩,⟨Z1383,(R (R Z6121 u21 21) u85 85),Z1383,Z1383⟩,⟨(R (R Z2131 u73 73) u97 97),Z7239,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨(R Z641 u9 9),Z4773,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1535 32),Z6747,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2241,Z7416,Z2241,Z2241⟩,(R Z3050 u115 115)⟩,⟨⟨Z920,Z5146,Z920,Z920⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6977 u21 21) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2361 48),Z7590,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨Z293,Z3561,Z293,Z293⟩,⟨Z1254,Z5511,Z1254,Z1254⟩,⟨(R Z1998 u55 55),Z7129,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u116 Z2671 116)⟩,⟨⟨Z518,Z3813,Z518,Z518⟩,⟨Z1411,Z6290,Z1411,Z1411⟩,⟨Z2168,Z7297,Z2168,Z2168⟩,(R u113 Z2934 113)⟩,⟨⟨Z692,Z4916,Z692,Z692⟩,⟨(R u32 Z1578 32),(R (R Z6820 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z7448,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3121⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5214,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1843 u52 52),Z7045,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2404 48),(R (R Z7636 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3333⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3620,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1317,Z5636,Z1317,Z1317⟩,⟨Z2021,Z7157,Z2021,Z2021⟩,Z2749⟩,⟨⟨Z557,Z3859,Z557,Z557⟩,⟨(R u96 Z1456 96),(R (R Z6455 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2187,(R (R Z7332 u21 21) u85 85),Z2187,Z2187⟩,Z2982⟩,⟨⟨Z735,Z5027,Z735,Z735⟩,⟨(R u32 Z1628 32),Z6862,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2315,(R (R Z7504 u21 21) u85 85),Z2315,Z2315⟩,Z3155⟩,⟨⟨(R u116 Z1030 116),Z5266,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1873,Z7065,Z1873,Z1873⟩,⟨(R u112 Z2436 112),(R (R Z7658 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3422,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z1119 u21 21),Z5287,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1905,Z7071,Z1905,Z1905⟩,⟨(R u48 Z2458 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u67 Z343 67),Z3639,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1336,Z5727,Z1336,Z1336⟩,⟨(R u48 Z2035 48),Z7172,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2762⟩,⟨⟨Z568,Z3864,Z568,Z568⟩,⟨Z1472,(R (R Z6462 u21 21) u85 85),Z1472,Z1472⟩,⟨Z2200,(R (R Z7338 u21 21) u85 85),Z2200,Z2200⟩,Z2989⟩,⟨⟨Z740,Z5059,Z740,Z740⟩,⟨(R u32 Z1642 32),Z6891,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2327,(R (R Z7511 u21 21) u85 85),Z2327,Z2327⟩,Z3164⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3458,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨Z1949,(R (R Z7095 u21 21) u85 85),Z1949,Z1949⟩,⟨(R u112 Z2483 112),Z7702,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z382,Z3679,Z382,Z382⟩,⟨Z1356,Z6035,Z1356,Z1356⟩,⟨(R u112 Z2074 112),Z7224,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u119 Z2817 119)⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨(R Z1516 u85 85),Z6731,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2227,Z7376,Z2227,Z2227⟩,Z3028⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5110,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R (R Z6947 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2343,(R (R Z7568 u21 21) u85 85),Z2343,Z2343⟩,Z3205⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3514,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1224,Z5468,Z1224,Z1224⟩,⟨Z1969,(R (R Z7115 u21 21) u85 85),Z1969,Z1969⟩,⟨(R u113 Z2557 113),Z7774,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3733,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1397,Z6158,Z1397,Z1397⟩,⟨Z2144,Z7250,Z2144,Z2144⟩,(R Z2866 u52 52)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4807,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z6783,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3078 u52 52)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5167,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u51 Z1782 51),Z6985,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2377 112),Z7600,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3260⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3579,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1284,Z5591,Z1284,Z1284⟩,⟨Z2007,Z7138,Z2007,Z2007⟩,(R u116 (R Z2676 u115 115) 116)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3829,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R (R Z7308 u21 21) u85 85),Z2176,Z2176⟩,Z2946⟩,⟨⟨Z703,Z4932,Z703,Z703⟩,⟨(R u96 Z1600 96),(R (R Z6827 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z7463,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3132⟩,⟨⟨(R Z1013 u52 52),Z5242,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1850 116),Z7052,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2409 48),(R (R Z7643 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3430,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1134,Z5301,Z1134,Z1134⟩,⟨(R (R Z1920 u69 69) u97 97),Z7079,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u48 Z2466 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3649,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1340,Z5744,Z1340,Z1340⟩,⟨(R u48 Z2045 48),Z7192,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2774⟩,⟨⟨Z588,Z3870,Z588,Z588⟩,⟨Z1485,(R (R Z6474 u21 21) u85 85),Z1485,Z1485⟩,⟨Z2206,Z7344,Z2206,Z2206⟩,Z2994⟩,⟨⟨Z761,Z5064,Z761,Z761⟩,⟨(R u96 Z1646 96),(R (R Z6905 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2331,Z7524,Z2331,Z2331⟩,Z3179⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3464,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u119 Z1184 119),Z5435,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1954,Z7099,Z1954,Z1954⟩,⟨(R u113 Z2507 113),Z7709,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z395,Z3697,Z395,Z395⟩,⟨Z1360,Z6063,Z1360,Z1360⟩,⟨Z2084,(R (R Z7230 u21 21) u85 85),Z2084,Z2084⟩,(R u119 Z2827 119)⟩,⟨⟨(R u5 Z626 5),Z4734,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1520 32),Z6737,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z7404,Z2231,Z2231⟩,Z3035⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6962,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2347,(R (R Z7573 u21 21) u85 85),Z2347,Z2347⟩,Z3210⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3534,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1238 96),Z5476,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1973,Z7119,Z1973,Z1973⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7795,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨Z1401,(R (R Z6185 u21 21) u85 85),Z1401,Z1401⟩,⟨Z2158,Z7262,Z2158,Z2158⟩,(R u116 Z2885 116)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4811,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u51 Z943 51),Z5185,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u67 Z1800 67),Z7008,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2387 112),Z7613,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z308,Z3613,Z308,Z308⟩,⟨(R (R Z1304 u73 73) u81 81),Z5613,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2014,Z7144,Z2014,Z2014⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z544,Z3842,Z544,Z544⟩,⟨(R u96 Z1440 96),(R (R Z6404 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2180,Z7315,Z2180,Z2180⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z714,Z4971,Z714,Z714⟩,⟨(R u96 Z1604 96),Z6846,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,(R (R Z7489 u21 21) u85 85),Z2305,Z2305⟩,Z3139⟩,⟨⟨Z1017,Z5259,Z1017,Z1017⟩,⟨Z1857,(R (R Z7056 u21 21) u85 85),Z1857,Z1857⟩,⟨(R u112 Z2429 112),(R (R Z7649 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3437,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1140,Z5306,Z1140,Z1140⟩,⟨Z1930,Z7085,Z1930,Z1930⟩,⟨(R u112 Z2474 112),(R (R Z7681 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z365,Z3656,Z365,Z365⟩,⟨Z1347,Z5860,Z1347,Z1347⟩,⟨(R u112 Z2058 112),Z7205,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2778⟩,⟨⟨Z595,Z3875,Z595,Z595⟩,⟨Z1499,(R (R Z6489 u21 21) u85 85),Z1499,Z1499⟩,⟨Z2211,Z7355,Z2211,Z2211⟩,Z2998⟩,⟨⟨Z765,Z5068,Z765,Z765⟩,⟨(R u96 Z1650 96),Z6916,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2335,Z7532,Z2335,Z2335⟩,Z3184⟩⟩,⟨⟨⟨Z184,Z3489,Z184,Z184⟩,⟨(R u32 Z1206 32),Z5439,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1958,Z7105,Z1958,Z1958⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7730,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z404,Z3704,Z404,Z404⟩,⟨Z1375,Z6102,Z1375,Z1375⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7236 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨(R u5 Z633 5),Z4751,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1531 32),Z6743,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2238,Z7413,Z2238,Z2238⟩,(R Z3046 u115 115)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5143,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6973 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2351 48),Z7578,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3235 u55 55)⟩⟩,⟨⟨⟨Z262,Z3555,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5497,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z7125,Z1977,Z1977⟩,⟨(R u116 Z2668 116),Z7817,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3763,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1407,(R (R Z6246 u21 21) u85 85),Z1407,Z1407⟩,⟨Z2165,Z7270,Z2165,Z2165⟩,(R u113 Z2928 113)⟩,⟨⟨Z678,Z4861,Z678,Z678⟩,⟨(R u32 Z1574 32),Z6809,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),Z7437,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3108⟩,⟨⟨(R u67 Z968 67),Z5208,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1819,Z7042,Z1819,Z1819⟩,⟨Z2401,(R (R Z7633 u21 21) u85 85),Z2401,Z2401⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z320,Z3617,Z320,Z320⟩,⟨Z1311,Z5632,Z1311,Z1311⟩,⟨Z2018,Z7153,Z2018,Z2018⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z548,Z3849,Z548,Z548⟩,⟨(R u96 Z1450 96),(R (R Z6450 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2184,(R (R Z7320 u21 21) u85 85),Z2184,Z2184⟩,Z2976⟩,⟨⟨Z720,Z4996,Z720,Z720⟩,⟨(R u96 Z1608 96),Z6854,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2312,(R (R Z7501 u21 21) u85 85),Z2312,Z2312⟩,Z3152⟩,⟨⟨Z1027,Z5263,Z1027,Z1027⟩,⟨(R u116 Z1863 116),Z7060,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2433 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨Z159,Z3452,Z159,Z159⟩,⟨(R Z1144 u85 85),Z5356,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1941,Z7090,Z1941,Z1941⟩,⟨(R u112 Z2478 112),Z7690,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z375,Z3665,Z375,Z375⟩,⟨Z1351,(R (R Z5981 u21 21) u85 85),Z1351,Z1351⟩,⟨(R u112 Z2067 112),Z7213,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2783⟩,⟨⟨Z613,Z3879,Z613,Z613⟩,⟨Z1508,Z6571,Z1508,Z1508⟩,⟨Z2218,Z7367,Z2218,Z2218⟩,Z3006⟩,⟨⟨Z774,Z5072,Z774,Z774⟩,⟨(R u96 Z1654 96),Z6921,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2339,Z7544,Z2339,Z2339⟩,Z3194⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3496,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1215 32),Z5454,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,(R (R Z7109 u21 21) u85 85),Z1963,Z1963⟩,⟨(R u113 Z2553 113),Z7746,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨Z1385,(R (R Z6122 u21 21) u85 85),Z1385,Z1385⟩,⟨(R (R Z2133 u73 73) u97 97),Z7241,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2840⟩,⟨⟨Z647,Z4779,Z647,Z647⟩,⟨(R u96 Z1546 96),(R (R Z6752 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,Z7421,Z2242,Z2242⟩,(R Z3051 u115 115)⟩,⟨⟨Z927,Z5147,Z927,Z927⟩,⟨Z1765,(R (R Z6979 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u48 Z2363 48),Z7592,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3563,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5537,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1999,Z7130,Z1999,Z1999⟩,(R u116 Z2672 116)⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,⟨Z1412,(R (R Z6301 u21 21) u85 85),Z1412,Z1412⟩,⟨Z2169,Z7300,Z2169,Z2169⟩,(R u113 Z2936 113)⟩,⟨⟨Z694,Z4923,Z694,Z694⟩,⟨(R u32 Z1579 32),(R (R Z6821 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z7450,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨(R Z1844 u52 52),Z7046,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2405 48),(R (R Z7638 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3632,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1327,Z5658,Z1327,Z1327⟩,⟨(R u119 Z2023 119),Z7164,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2754⟩,⟨⟨(R u67 Z558 67),Z3860,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1457 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2188,(R (R Z7333 u21 21) u85 85),Z2188,Z2188⟩,Z2984⟩,⟨⟨Z736,Z5029,Z736,Z736⟩,⟨(R u32 Z1629 32),Z6868,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2317,(R (R Z7505 u21 21) u85 85),Z2317,Z2317⟩,Z3156⟩,⟨⟨(R u116 Z1031 116),Z5267,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u5 Z1880 5),Z7066,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u112 Z2437 112),(R (R Z7659 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3424,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z1120 u21 21),Z5290,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1911,Z7072,Z1911,Z1911⟩,⟨(R u48 Z2459 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u67 Z344 67),Z3641,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1337,Z5733,Z1337,Z1337⟩,⟨(R u48 Z2038 48),(R (R Z7176 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2768⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,⟨Z1476,(R (R Z6463 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2203,(R (R Z7340 u21 21) u85 85),Z2203,Z2203⟩,Z2990⟩,⟨⟨Z747,Z5060,Z747,Z747⟩,⟨(R u96 Z1643 96),Z6893,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2328,Z7513,Z2328,Z2328⟩,Z3166⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3460,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1173 u55 55),Z5432,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1950,Z7096,Z1950,Z1950⟩,⟨(R u112 Z2484 112),Z7704,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z383,Z3680,Z383,Z383⟩,⟨Z1357,(R (R Z6053 u21 21) u85 85),Z1357,Z1357⟩,⟨(R u112 Z2076 112),(R (R Z7227 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u119 Z2821 119)⟩,⟨⟨(R u5 Z620 5),Z3884,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R Z1517 u85 85),Z6732,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2228,Z7382,Z2228,Z2228⟩,Z3029⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z6951,Z1723,Z1723⟩,⟨Z2344,(R (R Z7569 u21 21) u85 85),Z2344,Z2344⟩,Z3206⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3515,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1229 96),Z5469,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1970,(R (R Z7116 u21 21) u85 85),Z1970,Z1970⟩,⟨(R u113 Z2558 113),Z7775,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3735,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1398,Z6162,Z1398,Z1398⟩,⟨Z2145,Z7255,Z2145,Z2145⟩,(R u119 (R u116 Z2867 116) 119)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4808,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z6786,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u116 Z3080 116)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5178,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6989,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2378 112),Z7602,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z300,Z3589,Z300,Z300⟩,⟨Z1287,Z5603,Z1287,Z1287⟩,⟨(R u119 Z2009 119),Z7140,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u116 (R Z2677 u115 115) 116)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3830,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),(R (R Z6401 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z7310,Z2177,Z2177⟩,Z2958⟩,⟨⟨Z704,Z4935,Z704,Z704⟩,⟨(R u96 Z1601 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2292,Z7469,Z2292,Z2292⟩,Z3133⟩,⟨⟨(R Z1014 u52 52),Z5247,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z7053,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2410 48),(R (R Z7644 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3433,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1137,Z5303,Z1137,Z1137⟩,⟨(R (R Z1922 u69 69) u97 97),Z7080,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u48 Z2471 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3651,Z353,Z353⟩,⟨Z1341,Z5745,Z1341,Z1341⟩,⟨(R u48 Z2047 48),Z7195,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2775⟩,⟨⟨Z590,Z3872,Z590,Z590⟩,⟨Z1489,(R (R Z6482 u21 21) u85 85),Z1489,Z1489⟩,⟨Z2207,Z7345,Z2207,Z2207⟩,Z2995⟩,⟨⟨Z762,Z5065,Z762,Z762⟩,⟨(R u96 Z1647 96),Z6907,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,Z7528,Z2332,Z2332⟩,Z3180⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3465,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u119 Z1192 119),Z5436,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1955,Z7100,Z1955,Z1955⟩,⟨(R u113 Z2508 113),Z7710,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z400,Z3699,Z400,Z400⟩,⟨Z1363,Z6066,Z1363,Z1363⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7231 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u119 Z2828 119)⟩,⟨⟨(R u5 Z627 5),Z4737,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1521 32),Z6738,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z7408,Z2232,Z2232⟩,Z3037⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5140,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z6969,Z1749,Z1749⟩,⟨Z2348,(R (R Z7575 u21 21) u85 85),Z2348,Z2348⟩,Z3211⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3536,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1241 96),Z5479,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1974,Z7120,Z1974,Z1974⟩,⟨(R u116 Z2665 116),Z7796,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3760,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1402,Z6202,Z1402,Z1402⟩,⟨Z2159,Z7264,Z2159,Z2159⟩,(R u113 Z2921 113)⟩,⟨⟨Z671,Z4828,Z671,Z671⟩,⟨(R u96 Z1561 96),Z6804,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u51 Z945 51),Z5186,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u67 Z1809 67),Z7037,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2388 112),Z7615,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z309,Z3614,Z309,Z309⟩,⟨(R (R Z1305 u73 73) u81 81),Z5614,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u119 Z2015 119),Z7145,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u113 Z2712 113)⟩,⟨⟨Z545,Z3845,Z545,Z545⟩,⟨(R u96 Z1444 96),Z6414,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2181,Z7317,Z2181,Z2181⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z715,Z4981,Z715,Z715⟩,⟨(R u96 Z1605 96),Z6848,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2307,Z7490,Z2307,Z2307⟩,Z3141⟩,⟨⟨(R u116 Z1019 116),Z5260,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1858 116),Z7057,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2430 112),(R (R Z7650 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3439,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1141,Z5310,Z1141,Z1141⟩,⟨Z1931,Z7086,Z1931,Z1931⟩,⟨(R u112 Z2475 112),(R (R Z7685 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z366,Z3658,Z366,Z366⟩,⟨Z1348,Z5879,Z1348,Z1348⟩,⟨(R u112 Z2061 112),Z7206,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2780⟩,⟨⟨Z605,Z3876,Z605,Z605⟩,⟨Z1502,(R (R Z6490 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2212,Z7360,Z2212,Z2212⟩,Z2999⟩,⟨⟨Z771,Z5069,Z771,Z771⟩,⟨(R u96 Z1651 96),Z6917,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2336,Z7536,Z2336,Z2336⟩,Z3189⟩⟩,⟨⟨⟨Z185,Z3491,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5440,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1959,Z7106,Z1959,Z1959⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7732,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z405,Z3706,Z405,Z405⟩,⟨Z1376,Z6114,Z1376,Z1376⟩,⟨Z2110,(R (R Z7237 u21 21) u85 85),Z2110,Z2110⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z634,Z4757,Z634,Z634⟩,⟨(R u32 Z1532 32),Z6745,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z7414,Z2239,Z2239⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5144,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6974 u21 21) u85 85),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2352 48),Z7583,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R Z3236 u55 55)⟩⟩,⟨⟨⟨Z263,Z3559,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5499,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z7126,Z1990,Z1990⟩,⟨(R u116 Z2669 116),Z7825,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R Z511 u66 66),Z3764,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1409,Z6274,Z1409,Z1409⟩,⟨Z2166,Z7277,Z2166,Z2166⟩,(R u113 Z2930 113)⟩,⟨⟨Z679,Z4904,Z679,Z679⟩,⟨(R u32 Z1575 32),(R (R Z6818 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),Z7441,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3109⟩,⟨⟨(R u67 Z970 67),Z5209,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1822,Z7043,Z1822,Z1822⟩,⟨(R u48 Z2402 48),(R (R Z7634 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3326⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3618,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1315,Z5634,Z1315,Z1315⟩,⟨(R u119 Z2019 119),Z7155,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2724 113)⟩,⟨⟨(R u67 Z555 67),Z3854,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1451 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2185,Z7322,Z2185,Z2185⟩,Z2978⟩,⟨⟨Z721,Z5007,Z721,Z721⟩,⟨Z1624,Z6856,Z1624,Z1624⟩,⟨Z2313,(R (R Z7502 u21 21) u85 85),Z2313,Z2313⟩,Z3153⟩,⟨⟨(R u116 Z1028 116),Z5264,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1866,Z7061,Z1866,Z1866⟩,⟨(R u112 Z2434 112),(R (R Z7655 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨Z160,Z3454,Z160,Z160⟩,⟨(R Z1145 u85 85),Z5368,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1943,Z7092,Z1943,Z1943⟩,⟨(R u112 Z2480 112),Z7695,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z377,Z3671,Z377,Z377⟩,⟨Z1353,(R (R Z5983 u21 21) u85 85),Z1353,Z1353⟩,⟨(R u112 Z2070 112),(R (R Z7215 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2785⟩,⟨⟨Z614,Z3880,Z614,Z614⟩,⟨Z1511,Z6594,Z1511,Z1511⟩,⟨Z2219,Z7370,Z2219,Z2219⟩,(R u51 Z3008 51)⟩,⟨⟨Z775,Z5083,Z775,Z775⟩,⟨(R u96 Z1655 96),Z6925,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2340,Z7549,Z2340,Z2340⟩,Z3201⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3500,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1966,(R (R Z7110 u21 21) u85 85),Z1966,Z1966⟩,⟨(R u113 Z2554 113),Z7753,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3716,Z475,Z475⟩,⟨Z1388,(R (R Z6124 u21 21) u85 85),Z1388,Z1388⟩,⟨(R (R Z2134 u73 73) u97 97),Z7245,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R (R Z2861 u52 52) u55 55)⟩,⟨⟨Z648,Z4800,Z648,Z648⟩,⟨(R u96 Z1547 96),Z6765,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z7422,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3052⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5152,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1770,(R (R Z6980 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u48 Z2364 48),Z7594,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u119 Z3254 119)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3566,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5540,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z7132,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u116 Z2673 116)⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,⟨(R u32 Z1418 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z7302,Z2170,Z2170⟩,(R u113 Z2937 113)⟩,⟨⟨Z695,Z4926,Z695,Z695⟩,⟨(R u32 Z1580 32),(R (R Z6822 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z7451,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3128 u57 57)⟩,⟨⟨Z992,Z5230,Z992,Z992⟩,⟨Z1845,Z7048,Z1845,Z1845⟩,⟨(R u48 Z2406 48),(R (R Z7640 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3337⟩⟩,⟨⟨⟨Z334,Z3633,Z334,Z334⟩,⟨Z1330,Z5661,Z1330,Z1330⟩,⟨Z2025,Z7165,Z2025,Z2025⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨(R Z561 u73 73),Z3861,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1458 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,(R (R Z7334 u21 21) u85 85),Z2189,Z2189⟩,Z2985⟩,⟨⟨Z737,Z5040,Z737,Z737⟩,⟨(R u32 Z1636 32),Z6885,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2318,(R (R Z7507 u21 21) u85 85),Z2318,Z2318⟩,Z3157⟩,⟨⟨Z1036,Z5272,Z1036,Z1036⟩,⟨(R (R Z1892 u33 33) u53 53),Z7067,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2453,(R (R Z7660 u21 21) u85 85),Z2453,Z2453⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3427,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨(R Z1918 u97 97),Z7073,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u48 Z2461 48),(R (R Z7668 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u67 Z345 67),Z3644,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1338,Z5738,Z1338,Z1338⟩,⟨(R u48 Z2039 48),Z7178,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2770⟩,⟨⟨Z581,Z3868,Z581,Z581⟩,⟨Z1479,(R (R Z6465 u21 21) u85 85),Z1479,Z1479⟩,⟨Z2204,(R (R Z7341 u21 21) u85 85),Z2204,Z2204⟩,Z2991⟩,⟨⟨Z748,Z5062,Z748,Z748⟩,⟨(R u96 Z1644 96),Z6898,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2329,Z7522,Z2329,Z2329⟩,Z3167⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3462,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5433,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1951,Z7097,Z1951,Z1951⟩,⟨(R u112 Z2485 112),Z7705,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z391,Z3684,Z391,Z391⟩,⟨Z1358,(R (R Z6054 u21 21) u85 85),Z1358,Z1358⟩,⟨Z2079,(R (R Z7228 u21 21) u85 85),Z2079,Z2079⟩,(R u119 Z2822 119)⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨(R Z1518 u85 85),Z6734,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2229,Z7398,Z2229,Z2229⟩,Z3031⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5122,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6959 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2345,(R (R Z7570 u21 21) u85 85),Z2345,Z2345⟩,Z3207⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3528,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1232 96),Z5470,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1971,(R (R Z7117 u21 21) u85 85),Z1971,Z1971⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7790,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,⟨Z1399,Z6166,Z1399,Z1399⟩,⟨Z2146,Z7257,Z2146,Z2146⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨(R Z668 u69 69),Z4809,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1558 96),Z6788,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3081⟩,⟨⟨Z936,Z5183,Z936,Z936⟩,⟨Z1796,Z6990,Z1796,Z1796⟩,⟨(R u112 Z2385 112),Z7605,(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u5 Z302 5),Z3591,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5606,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2010,Z7142,Z2010,Z2010⟩,(R u116 (R Z2678 u115 115) 116)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3831,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2178,Z7311,Z2178,Z2178⟩,Z2959⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨(R u96 Z1602 96),Z6840,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,Z7472,Z2295,Z2295⟩,Z3134⟩,⟨⟨(R Z1015 u52 52),Z5253,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1854 116),Z7054,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2411 48),(R (R Z7645 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3434,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1138,Z5304,Z1138,Z1138⟩,⟨(R (R Z1923 u69 69) u97 97),Z7082,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2472 112),(R (R Z7679 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z354,Z3653,Z354,Z354⟩,⟨Z1342,Z5746,Z1342,Z1342⟩,⟨(R u48 Z2048 48),Z7199,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2776⟩,⟨⟨Z591,Z3873,Z591,Z591⟩,⟨(R Z1490 u21 21),(R (R Z6485 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2209,Z7346,Z2209,Z2209⟩,Z2996⟩,⟨⟨Z763,Z5066,Z763,Z763⟩,⟨(R u96 Z1648 96),Z6909,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,Z7529,Z2333,Z2333⟩,Z3181⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3467,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u119 Z1194 119),Z5437,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1956,Z7102,Z1956,Z1956⟩,⟨(R u113 Z2515 113),Z7715,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z401,Z3701,Z401,Z401⟩,⟨Z1372,Z6090,Z1372,Z1372⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7233 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u119 Z2833 119)⟩,⟨⟨Z628,Z4743,Z628,Z628⟩,⟨(R u32 Z1522 32),Z6739,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,Z7409,Z2236,Z2236⟩,Z3038⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5141,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1755,(R (R Z6971 u21 21) u85 85),Z1755,Z1755⟩,⟨(R u48 Z2349 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3233 u55 55)⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3551,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u96 Z1242 96),Z5483,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1975,Z7121,Z1975,Z1975⟩,⟨(R u116 Z2666 116),Z7815,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3761,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1404,Z6230,Z1404,Z1404⟩,⟨Z2162,Z7265,Z2162,Z2162⟩,(R u113 Z2924 113)⟩,⟨⟨Z676,Z4831,Z676,Z676⟩,⟨Z1570,(R (R Z6806 u21 21) u85 85),Z1570,Z1570⟩,⟨(R u48 Z2261 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3101⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5197,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7039,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2389 112),Z7616,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z310,Z3615,Z310,Z310⟩,⟨(R (R Z1306 u73 73) u81 81),Z5618,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2016,Z7149,Z2016,Z2016⟩,(R u113 Z2713 113)⟩,⟨⟨(R u67 Z546 67),Z3847,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1445 96),Z6442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2182,Z7318,Z2182,Z2182⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z717,Z4984,Z717,Z717⟩,⟨(R u96 Z1606 96),Z6851,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2309,Z7492,Z2309,Z2309⟩,Z3143⟩,⟨⟨(R u116 Z1022 116),Z5261,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1859,Z7058,Z1859,Z1859⟩,⟨(R u112 Z2431 112),(R (R Z7651 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨(R Z1142 u85 85),Z5314,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1934,Z7087,Z1934,Z1934⟩,⟨(R u112 Z2476 112),(R (R Z7686 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z372,Z3660,Z372,Z372⟩,⟨Z1349,Z5951,Z1349,Z1349⟩,⟨(R u112 Z2064 112),Z7208,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2781⟩,⟨⟨Z606,Z3877,Z606,Z606⟩,⟨Z1504,(R (R Z6491 u21 21) u85 85),Z1504,Z1504⟩,⟨Z2214,Z7362,Z2214,Z2214⟩,(R u51 Z3004 51)⟩,⟨⟨Z772,Z5070,Z772,Z772⟩,⟨(R u96 Z1652 96),Z6919,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2337,Z7537,Z2337,Z2337⟩,Z3191⟩⟩,⟨⟨⟨Z186,Z3493,Z186,Z186⟩,⟨(R u32 Z1210 32),Z5441,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1960,(R (R Z7107 u21 21) u85 85),Z1960,Z1960⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7738,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1380,Z6118,Z1380,Z1380⟩,⟨Z2115,Z7238,Z2115,Z2115⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨(R u5 Z638 5),Z4763,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1533 32),Z6746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,Z7415,Z2240,Z2240⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5145,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6975 u21 21) u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2359 48),Z7586,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u119 Z3248 119)⟩⟩,⟨⟨⟨Z289,Z3560,Z289,Z289⟩,⟨Z1250,Z5503,Z1250,Z1250⟩,⟨Z1992,Z7127,Z1992,Z1992⟩,⟨(R u116 Z2670 116),Z7831,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z512,Z3811,Z512,Z512⟩,⟨Z1410,Z6282,Z1410,Z1410⟩,⟨Z2167,(R (R Z7295 u21 21) u85 85),Z2167,Z2167⟩,(R u113 Z2933 113)⟩,⟨⟨Z680,Z4910,Z680,Z680⟩,⟨(R u32 Z1576 32),(R (R Z6819 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),Z7446,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3115⟩,⟨⟨(R u67 Z979 67),Z5211,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1840,Z7044,Z1840,Z1840⟩,⟨(R u48 Z2403 48),(R (R Z7635 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3328⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3619,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1316,Z5635,Z1316,Z1316⟩,⟨(R u119 Z2020 119),Z7156,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2734⟩,⟨⟨(R u67 Z556 67),Z3858,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1452 96),(R (R Z6454 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2186,Z7329,Z2186,Z2186⟩,Z2979⟩,⟨⟨Z723,Z5014,Z723,Z723⟩,⟨(R u32 Z1627 32),Z6861,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2314,(R (R Z7503 u21 21) u85 85),Z2314,Z2314⟩,Z3154⟩,⟨⟨Z1029,Z5265,Z1029,Z1029⟩,⟨Z1871,Z7063,Z1871,Z1871⟩,⟨(R u112 Z2435 112),(R (R Z7657 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨Z161,Z3455,Z161,Z161⟩,⟨(R Z1146 u85 85),Z5418,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1946,Z7093,Z1946,Z1946⟩,⟨(R u112 Z2481 112),Z7697,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z378,Z3675,Z378,Z378⟩,⟨Z1354,Z6026,Z1354,Z1354⟩,⟨(R u112 Z2071 112),Z7217,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u119 Z2815 119)⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,⟨(R Z1513 u85 85),Z6686,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2223,Z7374,Z2223,Z2223⟩,Z3018⟩,⟨⟨Z777,Z5089,Z777,Z777⟩,⟨(R u96 Z1656 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2341,Z7564,Z2341,Z2341⟩,Z3202⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3505,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1219 32),Z5460,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1967,(R (R Z7111 u21 21) u85 85),Z1967,Z1967⟩,⟨(R u113 Z2555 113),Z7769,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨Z1390,Z6126,Z1390,Z1390⟩,⟨(R (R Z2135 u73 73) u97 97),Z7246,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z2864 u55 55)⟩,⟨⟨Z654,Z4802,Z654,Z654⟩,⟨(R u96 Z1548 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),(R (R Z7423 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3073 u52 52)⟩,⟨⟨(R Z931 u81 81),Z5160,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u51 Z1771 51),(R (R Z6981 u21 21) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2375 112),Z7596,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u119 Z3255 119)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3569,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5541,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z7135,Z2004,Z2004⟩,(R u116 Z2674 116)⟩,⟨⟨Z531,Z3826,Z531,Z531⟩,⟨(R u32 Z1419 32),(R (R Z6304 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,Z7305,Z2171,Z2171⟩,(R u113 Z2939 113)⟩,⟨⟨Z697,Z4929,Z697,Z697⟩,⟨(R u32 Z1582 32),(R (R Z6824 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z7459,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z1001,Z5236,Z1001,Z1001⟩,⟨Z1846,Z7050,Z1846,Z1846⟩,⟨(R u48 Z2407 48),(R (R Z7641 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3339⟩⟩,⟨⟨⟨Z335,Z3635,Z335,Z335⟩,⟨Z1333,Z5712,Z1333,Z1333⟩,⟨Z2030,Z7170,Z2030,Z2030⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,⟨Z1463,(R (R Z6460 u21 21) u85 85),Z1463,Z1463⟩,⟨Z2191,(R (R Z7335 u21 21) u85 85),Z2191,Z2191⟩,Z2987⟩,⟨⟨Z738,Z5057,Z738,Z738⟩,⟨(R u32 Z1638 32),Z6888,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2319,(R (R Z7509 u21 21) u85 85),Z2319,Z2319⟩,Z3158⟩,⟨⟨Z1095,Z5280,Z1095,Z1095⟩,⟨Z1899,Z7068,Z1899,Z1899⟩,⟨(R u48 Z2456 48),(R (R Z7662 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34078 ok34078)
