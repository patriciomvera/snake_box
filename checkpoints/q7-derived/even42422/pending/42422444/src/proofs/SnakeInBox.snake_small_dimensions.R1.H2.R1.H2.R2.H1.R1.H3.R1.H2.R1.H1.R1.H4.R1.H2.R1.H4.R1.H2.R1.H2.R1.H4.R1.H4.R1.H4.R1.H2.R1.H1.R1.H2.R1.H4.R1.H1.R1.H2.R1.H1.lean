import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37602 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3522871) (lf 1107966880113016852) (lf 1171593)) (node (lf 103915460059301) (lf 981880382318559260) (lf 1098993765584617542) (lf 103915460059301)) (node (lf 5839118407) (lf 9371846811632964010042) (lf 5839118407) (lf 5839118407)) (node (lf 14967038111) (lf 6567671468958578475016) (lf 14967038111) (lf 14967038111))) (node (node (lf 26939175854089) (lf 3506559) (lf 7231862351899992031258) (lf 26939175854089)) (node (lf 31339638579237) (lf 8043564129339985739806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448523) (lf 88519813693448) (lf 14027448523) (lf 14027448523)) (node (lf 138554573095084) (lf 909801896486158344) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 119307280490633) (lf 9371864802941729341456) (lf 90166933372964) (lf 119307280490633)) (node (lf 8120639529) (lf 9371783751342576058408) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 88520753217558) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 1125976880844423180) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3489988645) (lf 7527172385566955733016) (lf 9002920928561263624234) (lf 3489988645)) (node (lf 12685058221) (lf 7600959373956556062766) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 1125993376136511530) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634616894) (lf 1098956382189174798) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10268844169) (lf 3490125) (lf 6051225692985136201750) (lf 10268844169)) (node (lf 25841409253391) (lf 1135007169977434140) (lf 9224471026222716846154) (lf 25841409253391)) (node (lf 118760746287240) (lf 9150566947541339553850) (lf 118760746287240) (lf 118760746287240)) (node (lf 663585) (lf 666607516339306504) (lf 663585) (lf 663585))) (node (node (lf 7674638256168252833928) (lf 837748699420655632) (lf 882790194058133530) (lf 7674638256168252833928)) (node (lf 99517816152213) (lf 7896044219945569435678) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 909815644810723340) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161131920359472) (lf 9224479997138087886856) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14631026843) (lf 981868287690506264) (lf 765703200816054310) (lf 14631026843)) (node (lf 67624059232307) (lf 6641611587432091074604) (lf 67624059232307) (lf 67624059232307)) (node (lf 65426781003847) (lf 1098966830100152346) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 666610817155891214) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745435815) (lf 9371900836136794882072) (lf 9002893911361545863218) (lf 11745435815)) (node (lf 12819325087) (lf 7896107282434980642868) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 945863684692525124) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105593) (lf 9224470993237368012814) (lf 2105593) (lf 2105593)))) (node (node (node (lf 41784394776589) (lf 3490145) (lf 7748398205363540017174) (lf 41784394776589)) (node (lf 3288719401) (lf 1135017065582231580) (lf 3288719401) (lf 3288719401)) (node (lf 44535388921925) (lf 8043744298613848326220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885))) (node (node (lf 1237015) (lf 7895918111459421437968) (lf 1098962979259219994) (lf 1237015)) (node (lf 30239992635415) (lf 8043708244528061857822) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 882794047180668942) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 9002686724887965515788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870935) (lf 7822176175558769311768) (lf 91266445000742) (lf 34636696870935)) (node (lf 138001394393267) (lf 7822239236948668891180) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061571222) (lf 1125990077601628196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140467) (lf 7231862345302922264590) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97318121824421) (lf 954849988058529820) (lf 9224317890641246437426) (lf 97318121824421)) (node (lf 466977) (lf 9371909858729212428340) (lf 466977) (lf 466977)) (node (lf 6241869901) (lf 10805379142) (lf 6241869901) (lf 6241869901)) (node (lf 3473689) (lf 738671707447132180) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42884040736783) (lf 3449251) (lf 9076680872263355498518) (lf 42884040736783)) (node (lf 16174686377) (lf 1144031961552699420) (lf 16174686377) (lf 16174686377)) (node (lf 121509793849485) (lf 725156514947497992) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161865) (lf 7453250292487068925960) (lf 7584161865) (lf 7584161865))) (node (node (lf 14429708439) (lf 7379481334988652527632) (lf 7453250307880231714852) (lf 14429708439)) (node (lf 135801968418967) (lf 6715425583125804515368) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 801729254290505748) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 765688909446594572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7010483411371519295630) (lf 7822230218754297856024) (lf 801734199140040746) (lf 7010483411371519295630)) (node (lf 9224218816401005428890) (lf 9371846803936382615596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384969) (lf 1107976778603741222) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 9076563774274997141518) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11678351531) (lf 981877083783626780) (lf 945863680867319876) (lf 11678351531)) (node (lf 1450145) (lf 7896125297933001785398) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 1126010968322555978) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 7231925398996240449556) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1368207) (lf 3440961) (lf 9002920916466635718676) (lf 1368207)) (node (lf 12684992683) (lf 918833285130780700) (lf 135247849914438) (lf 12684992683)) (node (lf 57729259987013) (lf 9298077849736501100602) (lf 57729259987013) (lf 57729259987013)) (node (lf 778333) (lf 6051171642093026263048) (lf 778333) (lf 778333))) (node (node (lf 82208726765350394861289480) (lf 6346364587667236257808) (lf 9076536759274302636058) (lf 82208726765350394861289480)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 13893197967) (lf 725160913262510092) (lf 13893197967) (lf 13893197967)) (node (lf 17114734799) (lf 1107960283043250184) (lf 17114734799) (lf 17114734799))) (node (node (lf 7969822190145161560200) (lf 711652306021744664) (lf 7748542328248197529636) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 9371846801737359360040) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 747686059164614682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421719) (lf 945832894541742092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 9298059816646293913624) (lf 9002956957358282653738) (lf 125906229502117)) (node (lf 4228341815) (lf 7379517383576880857140) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 97865192489010) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114816735) (lf 909805197034340366) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13490135177) (lf 3424597) (lf 9076491721079005593622) (lf 13490135177)) (node (lf 11879702699) (lf 927843783054671900) (lf 1126015363751673938) (lf 11879702699)) (node (lf 50033081294923) (lf 7896161336625625464904) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827025) (lf 6567716504954852261896) (lf 1827025) (lf 1827025))) (node (node (lf 46732801155093) (lf 954842291477118992) (lf 9002893898167406329882) (lf 46732801155093)) (node (lf 134702591025317) (lf 9297996769550045495326) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 88520082128908) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 9002650696090946486284) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944730714125) (lf 6641539518842936737816) (lf 9224137740059081523238) (lf 15944730714125)) (node (lf 34638576115755) (lf 6862999537914772619308) (lf 34638576115755) (lf 34638576115755)) (node (lf 65426780905495) (lf 765702107411333156) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315284664) (lf 6051207674188580175886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1384489) (lf 9298140881439586730008) (lf 97863514767410) (lf 1384489)) (node (lf 17114325175) (lf 7822338320538517733428) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 1098986072023400516) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 675621312663830548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13691388045) (lf 3424615) (lf 7231925400095752077334) (lf 13691388045)) (node (lf 3288702993) (lf 963882476215304220) (lf 3288702993) (lf 3288702993)) (node (lf 51132458639373) (lf 9371927886321861476428) (lf 51132458639373) (lf 51132458639373)) (node (lf 1876133) (lf 7453223270889304653832) (lf 1876133) (lf 1876133))) (node (node (lf 47832447049751) (lf 6641602564839673528336) (lf 9224470999834437779482) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 8043744273325080887326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133055269994707) (lf 945844441963970574) (lf 133055269994707) (lf 133055269994707)) (node (lf 65978550091828) (lf 738667309400621068) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 52231030431771) (lf 6715389545532692463640) (lf 909818391173873702) (lf 52231030431771)) (node (lf 105015911276699) (lf 7379535393577343860780) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 801732003941990438) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 738668411193950222) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6789194545579406164104) (lf 1116979577059786780) (lf 9224480020227832070194) (lf 6789194545579406164104)) (node (lf 96718788214909369626001440) (lf 7527109351664846848054) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 134151224066118) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 7231871355800711905300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 96217938927759) (lf 3375485) (lf 82470351978518) (lf 96217938927759)) (node (lf 3624304691) (lf 1144034160575987740) (lf 3624304691) (lf 3624304691)) (node (lf 14027432077) (lf 725162012505718792) (lf 14027432077) (lf 14027432077)) (node (lf 66527500509225) (lf 9224137723566407106568) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13745439023113) (lf 9371756716550672252944) (lf 7231925407792333471780) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 7896017203845363302440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400518164) (lf 88520618721300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618382004) (lf 801717706465624076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843072142) (lf 9371756720948718764056) (lf 7748515309948968140842) (lf 8191210140627843072142)) (node (lf 4094124077) (lf 8043699245025388494892) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 93463186325537) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227422780) (lf 7748434229762512535566) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 26941055131685) (lf 837764092583575580) (lf 1098986069003403332) (lf 26941055131685)) (node (lf 5100863557) (lf 7896134305132256542774) (lf 5100863557) (lf 5100863557)) (node (lf 6376054863) (lf 1098993766457311314) (lf 6376054863) (lf 6376054863)) (node (lf 3440941) (lf 9002812830075578630164) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 22541666230281) (lf 3547567) (lf 9076743921558627172372) (lf 22541666230281)) (node (lf 11879686285) (lf 1135006070465789980) (lf 1126035154961088582) (lf 11879686285)) (node (lf 48933166948361) (lf 7896161328929044070458) (lf 48933166948361) (lf 48933166948361)) (node (lf 778273) (lf 7453124191697502322696) (lf 778273) (lf 778273))) (node (node (lf 82209907429036952849055752) (lf 7895891089861657165840) (lf 765696603746287642) (lf 82209907429036952849055752)) (node (lf 93091568025198314593337364) (lf 7379517371482252951582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 738678858970333196) (lf 5436465225) (lf 5436465225)) (node (lf 17047617742) (lf 945830695518486536) (lf 17047617742) (lf 17047617742))) (node (node (lf 50031738724379) (lf 810731499300290584) (lf 945846088681275428) (lf 50031738724379)) (node (lf 16711622837) (lf 8043699242826365239336) (lf 16711622837) (lf 16711622837)) (node (lf 9003002017000365523092) (lf 84667093229594) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371822262) (lf 1107962482066784268) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125356406538405) (lf 7896125281440327368728) (lf 1125993373519118378) (lf 125356406538405)) (node (lf 4228309039) (lf 9371765743541136310324) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961242) (lf 945853786940391474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114587327) (lf 945833994053369870) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 7453223278585886048278) (lf 110512261243017)) (node (lf 96218744414351) (lf 1080966172666970140) (lf 1108019656671527016) (lf 96218744414351)) (node (lf 6040436811) (lf 9371909869724328706120) (lf 6040436811) (lf 6040436811)) (node (lf 1810641) (lf 675614717875765256) (lf 1810641) (lf 1810641))) (node (node (lf 46182978224149) (lf 1116971880478375952) (lf 84669375234074) (lf 46182978224149)) (node (lf 134702322458773) (lf 8043681222930297585694) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027399313) (lf 1125988426924900364) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 7231790286609372577804) (lf 16846348531) (lf 16846348531))) (node (node (lf 51129237069837) (lf 7822131139562495524888) (lf 882796791127900198) (lf 51129237069837)) (node (lf 67624193450011) (lf 7822230229749414133804) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215052822) (lf 882795697723179044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 9002686725987477143566) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 774706000279355420) (lf 7748542335944778924082) (lf 57727112241189)) (node (lf 516157) (lf 9371864822732938641460) (lf 516157) (lf 516157)) (node (lf 9224371956933029675210) (lf 1126007669787672644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 9076473705580984451092) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1171471) (lf 3441009) (lf 801723204023762966) (lf 1171471)) (node (lf 11879702701) (lf 981897974504865820) (lf 11879702701) (lf 11879702701)) (node (lf 12249052440094493409292) (lf 9372081013107238862932) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 974953) (lf 9076536749378697986056) (lf 974953) (lf 974953))) (node (node (lf 47282624118807) (lf 7527046280379342618640) (lf 747687702794911780) (lf 47282624118807)) (node (lf 101717107957927) (lf 9371927861033094037534) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 1125988427059118094) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576213) (lf 7231871351402665394188) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664369572614550798350) (lf 7895981166252251250712) (lf 1098969576328986662) (lf 86441664369572614550798350)) (node (lf 102816351084699) (lf 8855274919476792344620) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401625) (lf 91268122722342) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 747675608167006222) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1400875) (lf 783718697226534940) (lf 1098986069003124804) (lf 1400875)) (node (lf 1564833) (lf 7527172402059630149686) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 137447141326881) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 9002758786880050085908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13892837519) (lf 3473789) (lf 9002920917566147346454) (lf 13892837519)) (node (lf 133602945179827) (lf 6641602572536254922782) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117504253868195217548) (lf 765686712101060616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517069) (lf 7748434226463977652232) (lf 16980517069) (lf 16980517069))) (node (node (lf 84628054144109948558278664) (lf 7527172381168909221904) (lf 9002812838871671652388) (lf 84628054144109948558278664)) (node (lf 3825655861) (lf 7379517376979811090472) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 945837294265974804) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523817079) (lf 882782499758440460) (lf 8523817079) (lf 8523817079))) (node (node (lf 270361) (lf 7896026202248525037592) (lf 909820588183830570) (lf 270361)) (node (lf 4094074909) (lf 9371900847131911159852) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 909820594022334506) (lf 16711884953) (lf 16711884953)) (node (lf 16980598973) (lf 882783596988366862) (lf 16980598973) (lf 16980598973))) (node (node (lf 26941055082509) (lf 954857684640038940) (lf 9224471022924181962820) (lf 26941055082509)) (node (lf 1026937276964864197) (lf 8043744286519220420662) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6375989279) (lf 135250735710312) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 882786897804951572) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 21991843299337) (lf 3490121) (lf 1125981278891212820) (lf 21991843299337)) (node (lf 12684992653) (lf 918834384642424860) (lf 1098989367538286666) (lf 12684992653)) (node (lf 99135754527527676485861384) (lf 8043744288718243676218) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 729169) (lf 9224011622776840503304) (lf 729169) (lf 729169))) (node (node (lf 114908697043081) (lf 774698303697944592) (lf 7748434236359582302234) (lf 114908697043081)) (node (lf 134702591025331) (lf 7379535385880762466334) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 801729253753634828) (lf 5436448785) (lf 5436448785)) (node (lf 17047339182) (lf 1107960283043528712) (lf 17047339182) (lf 17047339182))) (node (node (lf 49481915793435) (lf 918817891967795224) (lf 1107975676206317604) (lf 49481915793435)) (node (lf 9150418326558640242840) (lf 9371900844932887904296) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587159) (lf 909811795781828634) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 6567707501054132387854) (lf 2039929) (lf 2039929))) (node (node (lf 3691323431) (lf 7896134288639582126104) (lf 882803388197666866) (lf 3691323431)) (node (lf 8523341871) (lf 7896044232040197341236) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 1125997774183022642) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 1098956382189453326) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 747680006213517334) (lf 42333143965709)) (node (lf 12819226791) (lf 918844280247222300) (lf 12819226791) (lf 12819226791)) (node (lf 13826097355) (lf 7896161338824648720460) (lf 13826097355) (lf 13826097355)) (node (lf 1777825) (lf 693629114103578632) (lf 1777825) (lf 1777825))) (node (node (lf 14228324501) (lf 6862900443329807499280) (lf 909811794104107034) (lf 14228324501)) (node (lf 9002857885867424645268) (lf 8043699237328807100446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 49483795300435) (lf 738678859104550926) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846315699) (lf 666609717644263436) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 6346436649659320827928) (lf 9076680881059448520742) (lf 85837127663781805736280076)) (node (lf 67623924883483) (lf 9150395803058917769260) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804653068499) (lf 909817295487451172) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 7748326143371455447054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57728185999397) (lf 837756396002066460) (lf 9224281861844227407922) (lf 57728185999397)) (node (lf 499769) (lf 9298113875234985246772) (lf 499769) (lf 499769)) (node (lf 9224362949183415074970) (lf 111059332055110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522833) (lf 9002704743684521541652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43433863667727) (lf 3539313) (lf 882787995034877974) (lf 43433863667727)) (node (lf 11879686313) (lf 1144030862041055260) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849541) (lf 88520082333708) (lf 121509793849541) (lf 121509793849541)) (node (lf 974887) (lf 747672311913824264) (lf 974887) (lf 974887))) (node (node (lf 12282175639) (lf 8043555114444149587984) (lf 9076545771971115532324) (lf 12282175639)) (node (lf 105015642841255) (lf 7822194198753371848744) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135158341) (lf 747686058761961492) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 9076545758776975998988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122606218076311) (lf 6715425574329711493144) (lf 7231925411090868355114) (lf 122606218076311)) (node (lf 7010609527555859234970) (lf 7896107278036934131756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901705) (lf 91266444738593) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 7453250295785603809294) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 3892674603) (lf 918826688060915740) (lf 909834883848290372) (lf 3892674603)) (node (lf 1548449) (lf 9298059833138968330294) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 945866983227408458) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 7453250299084138692628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1187857) (lf 3383707) (lf 1107967979624923158) (lf 1187857)) (node (lf 133053122248883) (lf 8043555122140730982430) (lf 133053122248883) (lf 133053122248883)) (node (lf 43435743043599) (lf 909801896485855240) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980418733) (lf 882780298453483528) (lf 16980418733) (lf 16980418733))) (node (node (lf 84122774184073) (lf 7600977371862391160848) (lf 9002893903664964468772) (lf 84122774184073)) (node (lf 3825639465) (lf 9371765736944066543656) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319253) (lf 1107974028952256532) (lf 134704470319253) (lf 134704470319253)) (node (lf 8523800663) (lf 945832893065248780) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319057) (lf 7822257240352062128152) (lf 1107978974740922410) (lf 1319057)) (node (lf 8389107741) (lf 9371927868729675431980) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 93469293740074) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980353213) (lf 9224254820455253835790) (lf 16980353213) (lf 16980353213))) (node (node (lf 11068316686594672459788) (lf 1144008871808172060) (lf 1098989367538040902) (lf 11068316686594672459788)) (node (lf 125358554316997) (lf 7822320309438543102010) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587355) (lf 1108019656671526945) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 909808493555925012) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1237129) (lf 3522875) (lf 1125981278890934292) (lf 1237129)) (node (lf 95119232770189) (lf 819754091852234780) (lf 1108000964973576262) (lf 95119232770189)) (node (lf 47284235075655) (lf 7822338323837052616762) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587343) (lf 630578719320277000) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175837705) (lf 3539327) (lf 738675005982015514) (lf 26939175837705)) (node (lf 33538661834789) (lf 6715425577628246376478) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300559) (lf 1107974028146950152) (lf 114912858300559) (lf 114912858300559)) (node (lf 131956697825452) (lf 945830694041993224) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 6789122479188201341064) (lf 7896161305839299887120) (lf 1098968476817080356) (lf 6789122479188201341064)) (node (lf 8120639513) (lf 7822320299542938452008) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 141297311350806) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672215) (lf 909804097522712588) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3490021413) (lf 7822320290746845429784) (lf 9076707904856236048426) (lf 3490021413)) (node (lf 16980091061) (lf 7822338317239982850094) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195851) (lf 882803394304573490) (lf 67626341195851) (lf 67626341195851)) (node (lf 14093889002893577273406) (lf 1107963581578133518) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 11342585993) (lf 3539277) (lf 693636810684973078) (lf 11342585993)) (node (lf 34637770743823) (lf 1144014369366392860) (lf 9224480033421971603530) (lf 34637770743823)) (node (lf 118761216090248) (lf 9298140900131284402234) (lf 118761216090248) (lf 118761216090248)) (node (lf 106390194915959185433296928) (lf 666607518621007880) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1220629) (lf 900799095143366672) (lf 7453367395972985421850) (lf 1220629)) (node (lf 134702322573477) (lf 8043618172535514284062) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448521) (lf 945844441829752844) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161131920359472) (lf 7231763265011608305676) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 119859250970779) (lf 1116976278524887064) (lf 7748398214159633039398) (lf 119859250970779)) (node (lf 33539064422427) (lf 7527055302971760164908) (lf 33539064422427) (lf 33539064422427)) (node (lf 47834326425623) (lf 1107974029354909722) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554777) (lf 9002677718788222386190) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282306727) (lf 8043744270026546003992) (lf 9076680887656518287410) (lf 12282306727)) (node (lf 17114325179) (lf 8043681235024925491252) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 945863682545041476) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105585) (lf 9224480000436622770190) (lf 2105585) (lf 2105585)))) (node (node (node (lf 41784394874893) (lf 3514795) (lf 765694407004733462) (lf 41784394874893)) (node (lf 3288719377) (lf 1144024264971190300) (lf 3288719377) (lf 3288719377)) (node (lf 51132458688581) (lf 9298122895628379537484) (lf 51132458688581) (lf 51132458688581)) (node (lf 1982692) (lf 6567779555349635563528) (lf 1982692) (lf 1982692))) (node (node (lf 30238650343447) (lf 8043492064049366286352) (lf 1107970178648178714) (lf 30238650343447)) (node (lf 65424633258023) (lf 7896161313535881281566) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361361107) (lf 78070023462926) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 693631313126834188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915351) (lf 7895963151853741735960) (lf 1098969576328708134) (lf 52228882915351)) (node (lf 103916399583387) (lf 7896026213243641315372) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004270019068054) (lf 765703198936973345) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204713140443) (lf 738668408912248846) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 101716168335525) (lf 963857187447488540) (lf 1098976173398753330) (lf 101716168335525)) (node (lf 1056825) (lf 9371927873127721943092) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 8657895494) (lf 8389369947) (lf 8389369947)) (node (lf 3490073) (lf 7748371182666264117268) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10671497359) (lf 3473785) (lf 9224254824853300346902) (lf 10671497359)) (node (lf 16174686353) (lf 1080983764853276700) (lf 16174686353) (lf 16174686353)) (node (lf 13758980237) (lf 725157614459142152) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642313) (lf 7748398197666958622728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782210711) (lf 7527055287578597376016) (lf 765702103586127908) (lf 118209782210711)) (node (lf 135802505322663) (lf 7379508369780556333096) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 882786895388745748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 7231925394598193938444) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191075032088930599054) (lf 7896017195049270280216) (lf 9224173771055123808298) (lf 8191075032088930599054)) (node (lf 9224227823600260169882) (lf 7600977387255553949740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885015) (lf 1125991177113255974) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227619420) (lf 9224137726864941989902) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12483657899) (lf 1144006672784883740) (lf 9002956971651933814852) (lf 12483657899)) (node (lf 9445588753034933305504) (lf 8043699250522946633782) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 115459526295634) (lf 6376087631) (lf 6376087631)) (node (lf 3506473) (lf 801722102230433812) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1368215) (lf 3473729) (lf 9076707892761608142868) (lf 1368215)) (node (lf 11611234445) (lf 954862082686615580) (lf 137447141605446) (lf 11611234445)) (node (lf 40136939708425) (lf 9371864826031473524794) (lf 40136939708425) (lf 40136939708425)) (node (lf 778329) (lf 6272532570977943535624) (lf 778329) (lf 778329))) (node (node (lf 82209907356971112272592904) (lf 7526956208386795044880) (lf 6272640667264605274138) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 999913480378728590) (lf 666609719321985036) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114734767) (lf 1125974681821167624) (lf 17114734767) (lf 17114734767))) (node (node (lf 1269787) (lf 756688302966538264) (lf 909817291662245924) (lf 1269787)) (node (lf 16711622839) (lf 7600977385056530694184) (lf 16711622839) (lf 16711622839)) (node (lf 8117540287063797563540) (lf 765700457674129434) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421687) (lf 9002956940865608237068) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 98967590600869) (lf 9371846792941266337816) (lf 9224317886243199926314) (lf 98967590600869)) (node (lf 4228341807) (lf 7527091336166825705524) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 141299190120498) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114816703) (lf 9002920913168100835342) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 92919001391241) (lf 3539285) (lf 9224065673668950442006) (lf 92919001391241)) (node (lf 11879702695) (lf 954865381221548060) (lf 9076897078030818508882) (lf 11879702695)) (node (lf 49483258363979) (lf 9298113886230101524552) (lf 49483258363979) (lf 49483258363979)) (node (lf 2105567) (lf 7231799291609604079624) (lf 2105567) (lf 2105567))) (node (node (lf 46732801187861) (lf 963849490866077712) (lf 9224254827052323602458) (lf 46732801187861)) (node (lf 134702591025301) (lf 9371783745845017919518) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 76974471839756) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 9076437672385918910476) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537051025429) (lf 6862900447727854010392) (lf 801731997835083814) (lf 33537051025429)) (node (lf 34638576115739) (lf 7379508371979579588652) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 801730896981164065) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812229816) (lf 6272568603073497448462) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26940786663461) (lf 9371927857734559154200) (lf 1098976173398474802) (lf 26940786663461)) (node (lf 12819226783) (lf 7896125296833490157620) (lf 12819226783) (lf 12819226783)) (node (lf 120410684874907) (lf 1107993268392067105) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7748308132271480815636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112161729937549) (lf 3457383) (lf 801723201742061590) (lf 112161729937549)) (node (lf 3288670225) (lf 981896874993221660) (lf 3288670225) (lf 3288670225)) (node (lf 12249052440094493458500) (lf 9372081008709192351820) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16443547845) (lf 7748371176069194350600) (lf 16443547845) (lf 16443547845))) (node (node (lf 29688827412503) (lf 6715389541134645952528) (lf 9224480007033692536858) (lf 29688827412503)) (node (lf 93696104730989123407855654) (lf 8855419026968287068190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 133055538430163) (lf 88520216346638) (lf 133055538430163) (lf 133055538430163)) (node (lf 68177573347380) (lf 7748371178268217606156) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 34636696838159) (lf 7379472332187444281368) (lf 945847188192903206) (lf 34636696838159)) (node (lf 138001528610995) (lf 7527109346167288709164) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 882796797234806822) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857179) (lf 9002749776382260445198) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 828759099802173604) (lf 1134993975837704220) (lf 909834881834991684) (lf 828759099802173604)) (node (lf 1564861) (lf 7822257256844736544822) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 134149076582470) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 747678906701889556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 113810124972175) (lf 3391869) (lf 1098960780235685910) (lf 113810124972175)) (node (lf 3892740147) (lf 1144052852273938460) (lf 3892740147) (lf 3892740147)) (node (lf 14832738501) (lf 725164211529007112) (lf 14832738501) (lf 14832738501)) (node (lf 16980517093) (lf 7231925392399170682888) (lf 16980517093) (lf 16980517093))) (node (node (lf 31337759301653) (lf 7379517363785671557136) (lf 801730898323456036) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 8043591156435308150824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 909815645347594260) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 9002812825677532119052) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 882798992432857130) (lf 1318945)) (node (lf 4094124061) (lf 9371864818334892130348) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 93469293461546) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498824769596) (lf 801718805977251854) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 26941055131661) (lf 900814488306286620) (lf 1107993268392362052) (lf 26941055131661)) (node (lf 5637734469) (lf 7896161326730020814902) (lf 5637734469) (lf 5637734469)) (node (lf 8523604055) (lf 1108000967859552338) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 9076599806370551054356) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 40133852274697) (lf 3408201) (lf 9224317874148572020756) (lf 40133852274697)) (node (lf 103915460010125) (lf 1144013269854748700) (lf 945866979402203210) (lf 103915460010125)) (node (lf 57729259970569) (lf 8043735281518988918842) (lf 57729259970569) (lf 57729259970569)) (node (lf 761945) (lf 7748272096877392019464) (lf 761945) (lf 761945))) (node (node (lf 97316511015053) (lf 9371630615761105649680) (lf 765696606027989018) (lf 97316511015053)) (node (lf 93091568025198314593222676) (lf 7527091324072197799966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965263) (lf 1157515273583230988) (lf 7583965263) (lf 7583965263)) (node (lf 17047617710) (lf 9002956938666584981512) (lf 17047617710) (lf 17047617710))) (node (node (lf 50031738740763) (lf 819738698689249304) (lf 9002956954059747770404) (lf 50031738740763)) (node (lf 12416524441) (lf 9371864816135868874792) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834291348) (lf 88521021374490) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1117028513516011702) (lf 1125976880844701708) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125356406571173) (lf 8043699234030272217112) (lf 9076897056040585953322) (lf 125356406571173)) (node (lf 4228309023) (lf 7379535397975390371892) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 97867340251186) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 9002956941965119864846) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 900812294652559497) (lf 3391835) (lf 738672809240461334) (lf 900812294652559497)) (node (lf 11745452199) (lf 1116994970222805020) (lf 1126034055449444456) (lf 11745452199)) (node (lf 120410416455883) (lf 9298140907827865796680) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 9002686722688942260232) (lf 1810593) (lf 1810593))) (node (node (lf 46182978256917) (lf 1143993478645252112) (lf 1098962979258941466) (lf 46182978256917)) (node (lf 6936804533563976614036) (lf 7600977379558972555294) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948497) (lf 725160913396727822) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 666609715362562060) (lf 16577880275) (lf 16577880275))) (node (node (lf 85835946946058649289785356) (lf 7895918115857467949080) (lf 7748515307749944885286) (lf 85835946946058649289785356)) (node (lf 32439015923739) (lf 7896017206044386557996) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415315) (lf 90164651393057) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 9076473702282449567758) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112241161) (lf 783713199668314140) (lf 909824988243640370) (lf 57727112241161)) (node (lf 516153) (lf 7822347327737772490804) (lf 516153) (lf 516153)) (node (lf 8191345281055680184474) (lf 1126007667640188996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 9224047658170929299476) (lf 3440913) (lf 3440913)))) (node (node (node (lf 25840603766799) (lf 3457393) (lf 9002812831175090257942) (lf 25840603766799)) (node (lf 11879702697) (lf 963886874261880860) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082885) (lf 9298140915524447191126) (lf 114912724082885) (lf 114912724082885)) (node (lf 860231) (lf 9224110701968642834440) (lf 860231) (lf 860231))) (node (node (lf 10671562903) (lf 7600833256674315042832) (lf 7748380198661611896868) (lf 10671562903)) (node (lf 101717107957911) (lf 6641602578033813061672) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369429) (lf 725164212334313492) (lf 48933972369429) (lf 48933972369429)) (node (lf 134706483601589) (lf 747674508655378444) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664369572614550765582) (lf 8043555118842196099096) (lf 1107976775717945382) (lf 86441664369572614550765582)) (node (lf 138001260109995) (lf 9371783753541599313964) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 141298384814118) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513306) (lf 747675610448707598) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 32438747504683) (lf 810740295393411100) (lf 1107993268392083524) (lf 32438747504683)) (node (lf 2105535) (lf 7822320307239519846454) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 137449758998598) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 9076545763175022510100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13892968591) (lf 3506557) (lf 9076707893861119770646) (lf 13892968591)) (node (lf 133603213615283) (lf 6862963501421172195358) (lf 133603213615283) (lf 133603213615283)) (node (lf 1695823) (lf 801729253485199368) (lf 1695823) (lf 1695823)) (node (lf 16980517037) (lf 801715507442368520) (lf 16980517037) (lf 16980517037))) (node (node (lf 84628054252200188107210772) (lf 7600959357463881646096) (lf 882795691616272420) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 7527091329569755938856) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 88520618999828) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827109511255) (lf 9002893890470824935436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270353) (lf 8043600154838469885976) (lf 945849385739665450) (lf 270353)) (node (lf 8389107765) (lf 8043744281021662281772) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 945849391041364010) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067049149) (lf 7748515294555805351950) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33538124849165) (lf 963864884028997660) (lf 9224480030123436720196) (lf 33538124849165)) (node (lf 116561924391109) (lf 9371909859828724056118) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 141303753916520) (lf 8523603999) (lf 8523603999)) (node (lf 3457327) (lf 9002893894868871446548) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 39584029343753) (lf 3539273) (lf 9076897043945958047764) (lf 39584029343753)) (node (lf 6936768500368374268044) (lf 954863182198259740) (lf 1107996566927245386) (lf 6936768500368374268044)) (node (lf 118761216090308) (lf 9298122885732774887482) (lf 118761216090308) (lf 118761216090308)) (node (lf 1056857) (lf 5534689829625983565832) (lf 1056857) (lf 1056857))) (node (node (lf 114910844559501) (lf 783705503086903312) (lf 801725403047018522) (lf 114910844559501)) (node (lf 103915996995749) (lf 7527109338470707314718) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 882794047046451212) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1125974681821446152) (lf 1974385) (lf 1974385))) (node (node (lf 49481915809819) (lf 927825091356753944) (lf 1125990074984235044) (lf 49481915809819)) (node (lf 1531963) (lf 8043744278822639026216) (lf 1531963) (lf 1531963)) (node (lf 65426915254295) (lf 945844442769276954) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393833) (lf 7231790287708884205582) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691372583) (lf 7896161310237346398232) (lf 7453367409167124955186) (lf 3691372583)) (node (lf 8523341855) (lf 8043618184630142189620) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 107762944622660) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056881) (lf 1107963581578412046) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 747680008495218710) (lf 42334217707533)) (node (lf 11745419407) (lf 954873077803057180) (lf 11745419407) (lf 11745419407)) (node (lf 14631403723) (lf 8043735291414593568844) (lf 14631403723) (lf 14631403723)) (node (lf 2105553) (lf 693629116385280008) (lf 2105553) (lf 2105553))) (node (node (lf 116560313385109) (lf 7379409277394614468624) (lf 9076707896060143026202) (lf 116560313385109)) (node (lf 1499191) (lf 9150503881753393463326) (lf 1499191) (lf 1499191)) (node (lf 5772050515) (lf 747686058359308302) (lf 5772050515) (lf 5772050515)) (node (lf 16309182643) (lf 9224038646573628030988) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736230924) (lf 6641584554839210524696) (lf 9224254833649393369126) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 9371756731943835041836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 945846087204503585) (lf 122609976631447) (lf 122609976631447)) (node (lf 69277555056730) (lf 693632414920163342) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 57727112224777) (lf 900806791724777500) (lf 945853785262669874) (lf 57727112224777)) (node (lf 499761) (lf 9371900851529957670964) (lf 499761) (lf 499761)) (node (lf 9224371956382669815962) (lf 115459526115398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375385) (lf 9076491719979493965844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 25290780835855) (lf 3375481) (lf 7748515298953851863062) (lf 25290780835855)) (node (lf 11879686289) (lf 981902372551442460) (lf 11879686289) (lf 11879686289)) (node (lf 13758980293) (lf 10805583942) (lf 13758980293) (lf 13758980293)) (node (lf 581671) (lf 6567806576947399835656) (lf 581671) (lf 581671))) (node (node (lf 14429659287) (lf 8855211853688846254096) (lf 6567806592340562624548) (lf 14429659287)) (node (lf 135802505322675) (lf 7895981175048344272936) (lf 135802505322675) (lf 135802505322675)) (node (lf 46734814781461) (lf 1157516373631746068) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 7231889365801174908940) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105014032031887) (lf 6862999526919656341528) (lf 801734196858339370) (lf 105014032031887)) (node (lf 9224227824150620029098) (lf 8043681230626878980140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 91270270484518) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 7748398200965493506062) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 3892690987) (lf 927833887449874460) (lf 9002920942854914785348) (lf 3892690987)) (node (lf 2105533) (lf 9371846809433940754486) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 111061479784522) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 7748398204264028389396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9346855575561) (lf 3408255) (lf 1125982378402840598) (lf 9346855575561)) (node (lf 133053390684339) (lf 6862972508620426952734) (lf 133053390684339) (lf 133053390684339)) (node (lf 52232104534031) (lf 909815644542287880) (lf 52232104534031) (lf 52232104534031)) (node (lf 15369609389) (lf 7453367386077380771848) (lf 15369609389) (lf 15369609389))) (node (node (lf 101715094462613) (lf 7822338300747308433424) (lf 9076680879959936892964) (lf 101715094462613)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 1125988427461771284) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 76972793839628) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 7896044216647034552344) (lf 1125993373518839850) (lf 1351717)) (node (lf 12685107381) (lf 9150666019036560490540) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 141298653528106) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 909805195021041678) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318390292645) (lf 837765192095219740) (lf 1107996566926999622) (lf 97318390292645)) (node (lf 47834058006599) (lf 7896107285733515526202) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1126035157578367094) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 945837291111759892) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1368201) (lf 3375425) (lf 7748542319452104507412) (lf 1368201)) (node (lf 11611234469) (lf 837768490630152220) (lf 1126015363751493702) (lf 11611234469)) (node (lf 1646665) (lf 7896125300132025040954) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 630578721601978376) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361882121) (lf 684626310076760080) (lf 7748371185964799000602) (lf 44531361882121)) (node (lf 29140480991253) (lf 6862999530218191224862) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972619) (lf 639588115115261964) (lf 14966972619) (lf 14966972619)) (node (lf 138554572898476) (lf 74773770584072) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7969822190145161576596) (lf 9298113855443775946768) (lf 1107975676206039076) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 7896107275837910876200) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206549) (lf 1107974029086474262) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672183) (lf 9002920912068589207564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413531813) (lf 7896107267041817853976) (lf 9224281857446180896810) (lf 99517413531813)) (node (lf 16980091053) (lf 8043699246124900122670) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 97861232902177) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093889002893308837950) (lf 1125977980356050958) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13490069641) (lf 3359055) (lf 693636812966674454) (lf 13490069641)) (node (lf 11142112670088899641358) (lf 900822184887795740) (lf 1098993765584797778) (lf 11142112670088899641358)) (node (lf 972891882211803272) (lf 9371927876426256826426) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1827037) (lf 9002677715489687502856) (lf 1827037) (lf 1827037))) (node (node (lf 29139004497941) (lf 918813493921284112) (lf 7748515301152875118618) (lf 29139004497941)) (node (lf 134702322573461) (lf 8855274911780210950174) (lf 134702322573461) (lf 134702322573461)) (node (lf 16174948559) (lf 1157540562351046668) (lf 16174948559) (lf 16174948559)) (node (lf 1974481) (lf 639588117598289932) (lf 1974481) (lf 1974481))) (node (node (lf 14631256219) (lf 1134990677302804504) (lf 765703203097755686) (lf 14631256219)) (node (lf 67624059232299) (lf 7600842279266732589100) (lf 67624059232299) (lf 67624059232299)) (node (lf 65426781003799) (lf 1125988427864424474) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775325369) (lf 9076464695083194810382) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282355879) (lf 9298122867041077215256) (lf 909824986230341682) (lf 12282355879)) (node (lf 12819292335) (lf 9298059832039456702516) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 107762944901188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 6272568606372032331796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552868493) (lf 3539297) (lf 9002776802378071228438) (lf 112711552868493)) (node (lf 7583703087) (lf 927853678659469340) (lf 7583703087) (lf 7583703087)) (node (lf 42336231399437) (lf 9371909871923351961676) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 7231862342004387381256) (lf 2007269) (lf 2007269))) (node (node (lf 47830836387863) (lf 7527028265980833103888) (lf 1125984577426096154) (lf 47830836387863)) (node (lf 65424633258007) (lf 8043735266125826129950) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089990970954121427) (lf 88520216068110) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727329169461) (lf 693631315408535564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870927) (lf 9371702677753190219800) (lf 1107976775717666854) (lf 34636696870927)) (node (lf 138001394393243) (lf 8043600165833586163756) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568621101206) (lf 765703206922960934) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067229403) (lf 7453223274187839537166) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 92919941079177) (lf 981871586225405980) (lf 1107983372787712050) (lf 92919941079177)) (node (lf 401441) (lf 9372080995515052818484) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 17247830086) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 9002749779680795328532) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11745239183) (lf 3506553) (lf 909809593067552790) (lf 11745239183)) (node (lf 1466419) (lf 1117012562409111580) (lf 1466419) (lf 1466419)) (node (lf 14027432133) (lf 725160912994074632) (lf 14027432133) (lf 14027432133)) (node (lf 66528037642281) (lf 765686710423339016) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 963870386419859607) (lf 7600842263873569800208) (lf 9076563786369625047076) (lf 963870386419859607)) (node (lf 135801968320663) (lf 7527082322370501181480) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762089264516544363790356) (lf 882794047583322132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 801717704183922700) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843104918) (lf 8043591147639215128600) (lf 882798990151155754) (lf 8191210140627843104918)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 801734202965245994) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619388) (lf 7231925395697705566222) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12483674283) (lf 810742494416699420) (lf 9076743947946906239044) (lf 12483674283)) (node (lf 1613893) (lf 9298077847537477845046) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 1098993765584617505) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 7748434233061047418900) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 91269532598408) (lf 3506497) (lf 945837292588253204) (lf 91269532598408)) (node (lf 97318390243469) (lf 963869282075574300) (lf 1108019656671526982) (lf 97318390243469)) (node (lf 57729259986953) (lf 7822347331036307374138) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 6567680476157833232392) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072140) (lf 7600743184681767469072) (lf 747682205236772890) (lf 82209907429036952849072140)) (node (lf 93089501971846011145191444) (lf 8043591150937750011934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 725162012774154252) (lf 1712209) (lf 1712209)) (node (lf 16174932143) (lf 9002920909869565952008) (lf 16174932143) (lf 16174932143))) (node (node (lf 32437673631771) (lf 774702701744455704) (lf 9076707901557701165092) (lf 32437673631771)) (node (lf 12416622761) (lf 7822338313941447966760) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406036) (lf 801729254693158938) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310192311) (lf 9076743917160580661260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682631073957) (lf 7600977376260437671960) (lf 1098971775352242218) (lf 1026919682631073957)) (node (lf 4228341791) (lf 7822239241346715402292) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 909824992068845618) (lf 67626072629275) (lf 67626072629275)) (node (lf 17114783967) (lf 9076707889463073259534) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 7231862349700968775702) (lf 110511187435657)) (node (lf 11879702671) (lf 963872580610506780) (lf 9224471030620763357266) (lf 11879702671)) (node (lf 5235114059) (lf 9371900862525073948744) (lf 5235114059) (lf 5235114059)) (node (lf 1826977) (lf 675614715594063880) (lf 1826977) (lf 1826977))) (node (node (lf 28589181566997) (lf 981863889643995152) (lf 909811792090808346) (lf 28589181566997)) (node (lf 103915996881045) (lf 7600959365160463040542) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 1098966829160628236) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 9224011624975863758860) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237069845) (lf 7526983234382605828120) (lf 801732000116785190) (lf 51129237069845)) (node (lf 67624193450035) (lf 7527082324569524437036) (lf 67624193450035) (lf 67624193450035)) (node (lf 103366625961301253300994070) (lf 801730904430362660) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315055288) (lf 675618014128947214) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31338833174565) (lf 9372080980121890029592) (lf 1107983372787433522) (lf 31338833174565)) (node (lf 17114325167) (lf 8043699249423435006004) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855771) (lf 1107993271278157892) (lf 138003407855771) (lf 138003407855771)) (node (lf 3383707) (lf 675621314945531924) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13691617421) (lf 3506535) (lf 7453286328980669349910) (lf 13691617421)) (node (lf 7583703081) (lf 1135019264605519900) (lf 7583703081) (lf 7583703081)) (node (lf 100344237589254090412032012) (lf 9298122900026426048596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 738665112659066888) (lf 16443547813) (lf 16443547813))) (node (node (lf 47281013456919) (lf 6862963493724590800912) (lf 6567788577942053109796) (lf 47281013456919)) (node (lf 93696104730989123407855638) (lf 9150566932148176764958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133055538446547) (lf 1098966829294845966) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028083) (lf 738667311682322444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52228882882575) (lf 7527046284777389129752) (lf 9002956955159259398182) (lf 52228882882575)) (node (lf 105015911211163) (lf 7896044227642150830124) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401673) (lf 91264163037217) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857147) (lf 9076536752677232869390) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 828759099802173576) (lf 1144001175226662940) (lf 945863679390826564) (lf 828759099802173576)) (node (lf 1564857) (lf 7896044233139708969014) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 135250735710278) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 7748380189865518874644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 113811198713999) (lf 3416479) (lf 1107967979624644630) (lf 113811198713999)) (node (lf 3892756531) (lf 8043537107742221467678) (lf 3892756531) (lf 3892756531)) (node (lf 13758931085) (lf 738678858701897736) (lf 13758931085) (lf 13758931085)) (node (lf 16175112397) (lf 801715505160667144) (lf 16175112397) (lf 16175112397))) (node (node (lf 48929945346069) (lf 7527091316375616405520) (lf 7748434241857140441124) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 9371756729744811786280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 945837291111456788) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040562678857908) (lf 9076599801972504543244) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270367) (lf 7527091320773662916632) (lf 9002893906963499352106) (lf 270367)) (node (lf 8389107771) (lf 8043708252224643252268) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 93467145977898) (lf 16711885001) (lf 16711885001)) (node (lf 16980599029) (lf 9002812826777043746830) (lf 16980599029) (lf 16980599029))) (node (node (lf 33538124898341) (lf 918828887084204060) (lf 1126007667170279492) (lf 33538124898341)) (node (lf 5637767237) (lf 9298113876334496874550) (lf 5637767237) (lf 5637767237)) (node (lf 6376054815) (lf 1126015366369067090) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 882786895523250196) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 40134926016521) (lf 3424585) (lf 1098959680724336660) (lf 40134926016521)) (node (lf 12684992677) (lf 837769590141796380) (lf 9002956974950468698186) (lf 12684992677)) (node (lf 99135164195684672269221896) (lf 9298113878533520130106) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761937) (lf 639585920856735752) (lf 761937) (lf 761937))) (node (node (lf 114908697059469) (lf 711647907975233552) (lf 9076563780872066908186) (lf 114908697059469)) (node (lf 101716973740197) (lf 7822239229252087496734) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465169) (lf 747686058225090572) (lf 5436465169) (lf 5436465169)) (node (lf 16107815086) (lf 9076743914961557405704) (lf 16107815086) (lf 16107815086))) (node (node (lf 31887850700827) (lf 837753097467166744) (lf 9076743930354720194596) (lf 31887850700827)) (node (lf 16711622825) (lf 7896161319033439420456) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 84671052955674) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 9224479999337111142412) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1368103) (lf 9298077831044803428376) (lf 9224471008630530801706) (lf 1368103)) (node (lf 8523341879) (lf 7527109350565335220276) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 141299190399026) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 9076743918260092289038) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1155085) (lf 3490139) (lf 9076536757075279380502) (lf 1155085)) (node (lf 12819226795) (lf 1135009369000722460) (lf 1126035154961088616) (lf 12819226795)) (node (lf 119860593524939) (lf 9371927884122838220872) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777873) (lf 6051225685288554807304) (lf 1777873) (lf 1777873))) (node (node (lf 117110136316053) (lf 6346391609265000529936) (lf 1107970178647900186) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 7822338308443889827870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 725162012908371982) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 7453151215494289850380) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127537679366701088780) (lf 8043492068447412797464) (lf 882796793409601574) (lf 85837127537679366701088780)) (node (lf 67623924949035) (lf 8043591158634331406380) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311441748119) (lf 90170758578212) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 6051225688587089690638) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727649128485) (lf 810734797835190300) (lf 9002920932959310135346) (lf 57727649128485)) (node (lf 516145) (lf 7896161325630509187124) (lf 516145) (lf 516145)) (node (lf 9224371956933029675162) (lf 111055641034785) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457297) (lf 6051225691885624573972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43432789811215) (lf 3482023) (lf 9076599807470062682134) (lf 43432789811215)) (node (lf 11879702673) (lf 981901273039798300) (lf 11879702673) (lf 11879702673)) (node (lf 14027432139) (lf 9372081014206750490710) (lf 14027432139) (lf 14027432139)) (node (lf 860199) (lf 7231871349203642138632) (lf 860199) (lf 860199))) (node (node (lf 100615985504407) (lf 7822194185559232315408) (lf 747687705076613156) (lf 100615985504407)) (node (lf 135802102669491) (lf 6715389554328785485864) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995625029) (lf 693635715132768276) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 7748380185467472363532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87421577519247) (lf 9371720692151699734552) (lf 1125991174495862822) (lf 87421577519247)) (node (lf 138001260109979) (lf 7527172396562072010796) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901717) (lf 909818394999078950) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 7231889366900686536718) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 31888924573739) (lf 837761893560287260) (lf 1126007667170000964) (lf 31888924573739)) (node (lf 1548473) (lf 7896107283534492270646) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 137447611514950) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 7231889370199221420052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 113811198828687) (lf 3539325) (lf 945838392099880982) (lf 113811198828687)) (node (lf 102266796671155) (lf 7527046288075924013086) (lf 102266796671155) (lf 102266796671155)) (node (lf 44535523139599) (lf 882794046778015752) (lf 44535523139599) (lf 44535523139599)) (node (lf 16174915757) (lf 9002812823478508863496) (lf 16174915757) (lf 16174915757))) (node (node (lf 84628054252200188107210760) (lf 7822320286348798918672) (lf 7748515306650433257508) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7822239234749645635624) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 1098959680723755028) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 9076680866765797359628) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319071) (lf 9371765728147973521432) (lf 93465468256298) (lf 1319071)) (node (lf 4094009373) (lf 9371909854331165917228) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 945849388893880362) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 882783599270068238) (lf 16980549821) (lf 16980549821))) (node (node (lf 11068316686594672508964) (lf 981879282806915100) (lf 945866977925742662) (lf 11068316686594672508964)) (node (lf 125358017413317) (lf 9371927874227233570870) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967070935) (lf 137449758998632) (lf 14967070935) (lf 14967070935)) (node (lf 3522863) (lf 9076680871163843870740) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 39585103085577) (lf 3391821) (lf 9224470996535902896148) (lf 39585103085577)) (node (lf 1433647) (lf 963870381587218460) (lf 1126010965705162826) (lf 1433647)) (node (lf 972891882211803272) (lf 9371909862027747311674) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 729121) (lf 6051198663690790535176) (lf 729121) (lf 729121))) (node (node (lf 7674638256168252850316) (lf 810727101253779472) (lf 9076599809669085937690) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 7600896314765679738910) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436416017) (lf 882782501436162060) (lf 5436416017) (lf 5436416017)) (node (lf 1657395039200673872) (lf 9076897037348888281096) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 120409073901723) (lf 954846689523630104) (lf 9224480012531250675748) (lf 120409073901723)) (node (lf 33539064487979) (lf 9371909852132142661672) (lf 33539064487979) (lf 33539064487979)) (node (lf 65427317907539) (lf 1157540563290570778) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 666610814874189838) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29689901285415) (lf 8043735262827291246616) (lf 7748515314347014651954) (lf 29689901285415)) (node (lf 12819325111) (lf 9371783757939645825076) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139035) (lf 909834887673495620) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105599) (lf 1125977980356329486) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 765694404723032086) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 963880277192015900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14631420107) (lf 9298113888429124780108) (lf 14631420107) (lf 14631420107)) (node (lf 1712289) (lf 9002704737087451774984) (lf 1712289) (lf 1712289))) (node (node (lf 14228553877) (lf 7526983229984559317008) (lf 945840591123136538) (lf 14228553877)) (node (lf 31339772796951) (lf 9298077834343338311710) (lf 31339772796951) (lf 31339772796951)) (node (lf 6040485971) (lf 765700456868823054) (lf 6040485971) (lf 6040485971)) (node (lf 9224480056519836713138) (lf 675616914617319436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 909818389160575014) (lf 1302559)) (node (lf 103916399648939) (lf 7379517379178834346028) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804116164759) (lf 945846092506480676) (lf 135804116164759) (lf 135804116164759)) (node (lf 68177976049722) (lf 9076491716680959082510) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 89464347826477860678582280) (lf 918821190502694940) (lf 9002956961756329164850) (lf 89464347826477860678582280)) (node (lf 499745) (lf 8043744285419708792884) (lf 499745) (lf 499745)) (node (lf 1810525) (lf 115457378631750) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 6125057704176870785044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42882966880271) (lf 3408249) (lf 882787997316579350) (lf 42882966880271)) (node (lf 16174686381) (lf 1117010363385823260) (lf 16174686381) (lf 16174686381)) (node (lf 112713566560397) (lf 111061479989322) (lf 112713566560397) (lf 112713566560397)) (node (lf 1612353544764571686) (lf 7231889363602151653384) (lf 1612353544764571686) (lf 1612353544764571686))) (node (node (lf 118209782161559) (lf 9150359758868735950864) (lf 7231889378995314442276) (lf 118209782161559)) (node (lf 100617327796375) (lf 9371720700947792756776) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 765700457271476244) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 765688907164893196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 122606218076303) (lf 7379508360984463310872) (lf 7453286339975785627690) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 8855337969871575646252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 91268123000870) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 765690008958222350) (lf 2072701) (lf 2072701))) (node (node (lf 102816082665643) (lf 954855485616750620) (lf 9076707919149887209540) (lf 102816082665643)) (node (lf 1515697) (lf 7600977392753112088630) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 1098989370558283850) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 765693307493105684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 26939175854093) (lf 3441023) (lf 9076897045045469675542) (lf 26939175854093)) (node (lf 133053390700723) (lf 7379481342685233922078) (lf 133053390700723) (lf 133053390700723)) (node (lf 100948774286038799349235726) (lf 909801900177178632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980222125) (lf 882780300735184904) (lf 16980222125) (lf 16980222125))) (node (node (lf 119307280507029) (lf 7896125277042280857616) (lf 909817289648947236) (lf 119307280507029)) (node (lf 8120639541) (lf 7896044225443127574568) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 882794047717539862) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204444672243) (lf 1098955282677547020) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078370853) (lf 8043618169236979400728) (lf 7748542331546732412970) (lf 29140078370853)) (node (lf 12685107373) (lf 7822257252446690033710) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 1098971778372239402) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089087) (lf 945833992576876558) (lf 2089087) (lf 2089087))) (node (node (lf 97318390292621) (lf 918829986595848220) (lf 1126010965704917062) (lf 97318390292621)) (node (lf 5302198343) (lf 8043681238323460374586) (lf 5302198343) (lf 5302198343)) (node (lf 14967038159) (lf 5460866824533992112136) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 81370840350740) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1237135) (lf 3408193) (lf 909808495569223700) (lf 1237135)) (node (lf 103915460059277) (lf 900818886352863260) (lf 134148204068934) (lf 103915460059277)) (node (lf 48933166964805) (lf 8043699252721969889338) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587295) (lf 9002641686692668473352) (lf 17114587295) (lf 17114587295))) (node (node (lf 44533509398537) (lf 5829855753602429288464) (lf 738675008263716890) (lf 44533509398537)) (node (lf 64324987412517) (lf 7527082316872943042590) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609439694991) (lf 725157614727577612) (lf 122609439694991) (lf 122609439694991)) (node (lf 138553767592108) (lf 1098953083654291464) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 7969822190145161576584) (lf 9371900831738748370960) (lf 1125990074983956516) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 8043681228427855724584) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 738678859909857306) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775308983) (lf 9076707888363561631756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125905692598437) (lf 8043681219631762702360) (lf 945849387216158762) (lf 125905692598437)) (node (lf 1564735) (lf 6863008549512073887796) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 97867339972658) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816759) (lf 7748542316153569624078) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 11342651529) (lf 3391829) (lf 9002704744784033169430) (lf 11342651529)) (node (lf 97318524510375) (lf 918836583665713180) (lf 1108000964973756498) (lf 97318524510375)) (node (lf 1663051) (lf 9298077857433082495048) (lf 1663051) (lf 1663051)) (node (lf 1827033) (lf 6272568599774962565128) (lf 1827033) (lf 1827033))) (node (node (lf 46731190542357) (lf 927820693310242832) (lf 882790196339834906) (lf 46731190542357)) (node (lf 101716973625493) (lf 9150422816960100646942) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 76972793536524) (lf 14027448465) (lf 14027448465)) (node (lf 1974449) (lf 639588119879991308) (lf 1974449) (lf 1974449))) (node (node (lf 119859250970779) (lf 1143997876691763224) (lf 9076563787469136674854) (lf 119859250970779)) (node (lf 67624059232283) (lf 6715425585324827770924) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907527) (lf 747687708901818404) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058410315284696) (lf 5682272792713718054926) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 100067236446375) (lf 9371909843336049639448) (lf 945853783786176562) (lf 100067236446375)) (node (lf 12819292319) (lf 9371846808334429126708) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356763) (lf 1098986069003108385) (lf 138003676356763) (lf 138003676356763)) (node (lf 3482023) (lf 7231799298206673846292) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11543904397) (lf 3359079) (lf 9076563778673043652630) (lf 11543904397)) (node (lf 3288703017) (lf 954875276826345500) (lf 3288703017) (lf 3288703017)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876165) (lf 738665110377365512) (lf 1876165) (lf 1876165))) (node (node (lf 47832447000599) (lf 6420241635954756255760) (lf 9076897047244492931098) (lf 47832447000599)) (node (lf 65424633159703) (lf 9298113863140357341214) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130461395) (lf 909815644944941070) (lf 119861130461395) (lf 119861130461395)) (node (lf 68177774944340) (lf 9002704739286475030540) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 52228882915343) (lf 6641602569237720039448) (lf 1125991174495584294) (lf 52228882915343)) (node (lf 105015911276715) (lf 9371765739143089799212) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108007568553951382) (lf 1157518573862993958) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067229371) (lf 7748371179367729233934) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 97318121808009) (lf 1080950779503951900) (lf 1125997771565629490) (lf 97318121808009)) (node (lf 1056817) (lf 7379535399074901999670) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 134148203790369) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 6272640663966070390804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13892722831) (lf 3539321) (lf 945838390623387670) (lf 13892722831)) (node (lf 32439284441139) (lf 1135026961187029020) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 666607520298729480) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 9002776794681489833992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1253401) (lf 7379508356586416799760) (lf 9224137738959569895460) (lf 1253401)) (node (lf 7010591510958326464662) (lf 7822230227550390878248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 882786899482673172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 7748434228663000907788) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843104910) (lf 9297969744653746339864) (lf 7453367404769078444074) (lf 8191210140627843104910)) (node (lf 4094124085) (lf 7896125292435443646508) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 882798996258062378) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 801718803695550478) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1417261) (lf 819749693805658140) (lf 9224317900536851087428) (lf 1417261)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 1098993768604794962) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 801722104512135188) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1122313) (lf 3522881) (lf 9002956945263654748180) (lf 1122313)) (node (lf 11879686309) (lf 981883680853491740) (lf 1126034055449444422) (lf 11879686309)) (node (lf 44535120437257) (lf 8043708259921224646714) (lf 44535120437257) (lf 44535120437257)) (node (lf 1056863) (lf 639585918575034376) (lf 1056863) (lf 1056863))) (node (node (lf 82209907429036952849072136) (lf 7822104113566684741648) (lf 747682207518474266) (lf 82209907429036952849072136)) (node (lf 93091568025198314593337380) (lf 6863008537417445982238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 725164211797442572) (lf 5436465229) (lf 5436465229)) (node (lf 17114456239) (lf 9076707886164538376200) (lf 17114456239) (lf 17114456239))) (node (node (lf 50029859676187) (lf 783709901133414424) (lf 9224281854147646013476) (lf 50029859676187)) (node (lf 12416622745) (lf 7896125290236420390952) (lf 12416622745) (lf 12416622745)) (node (lf 9002984002601856041108) (lf 882794047985975322) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050661371822294) (lf 1098955282677825548) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 125355869667493) (lf 7822338305145354944536) (lf 1107978974741200938) (lf 125355869667493)) (node (lf 8523341883) (lf 7896026217641687826484) (lf 8523341883) (lf 8523341883)) (node (lf 104575551798932480008470554) (lf 945853789087875122) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17114783935) (lf 9224281842053018107918) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 110512261177481) (lf 3424599) (lf 738672806958759958) (lf 110512261177481)) (node (lf 105015105904807) (lf 981886979388424220) (lf 9224480037820018114642) (lf 105015105904807)) (node (lf 6040420427) (lf 9298122893429356281928) (lf 6040420427) (lf 6040420427)) (node (lf 1810649) (lf 7748308125674411048968) (lf 1810649) (lf 1810649))) (node (node (lf 46181367611413) (lf 1080943082922541072) (lf 945840589646643226) (lf 46181367611413)) (node (lf 134702859460773) (lf 7896107270340352737310) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 1107974028415385612) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 5682263784414951669772) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537051025421) (lf 7600770210677578252312) (lf 9076599816266155704358) (lf 33537051025421)) (node (lf 34638576050203) (lf 7600869300864496861228) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 801730902282879012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410180837560) (lf 675618016410648590) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 22542605918217) (lf 756691601501437980) (lf 1125997771565350962) (lf 22542605918217)) (node (lf 17114325151) (lf 9298077846437966217268) (lf 17114325151) (lf 17114325151)) (node (lf 138003407790235) (lf 1126007667169984545) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 9002686729286012026900) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112161729937549) (lf 3375473) (lf 7748434234160559046678) (lf 112161729937549)) (node (lf 7583703057) (lf 1144026463994478620) (lf 7583703057) (lf 7583703057)) (node (lf 12249052440094493458444) (lf 9371909876321398472788) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15369543845) (lf 9002749773083725561864) (lf 15369543845) (lf 15369543845))) (node (node (lf 47282624069655) (lf 7379472327789397770256) (lf 7231871364596804927524) (lf 47282624069655)) (node (lf 93696104730989123407757334) (lf 9298140884738121613342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1107974028549603342) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 6567788564747913576460) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86441664369572614550798358) (lf 7822194189957278826520) (lf 9076743931454231822374) (lf 86441664369572614550798358)) (node (lf 138001528610971) (lf 8043618180232095678508) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 91270270205990) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 9224110705267177717774) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 828759099802157192) (lf 774711497837576220) (lf 107759119417412) (lf 828759099802157192)) (node (lf 1564849) (lf 8043618185729653817398) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 141303753916486) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 747678908983590932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11745353871) (lf 3441021) (lf 1125982378402562070) (lf 11745353871)) (node (lf 102816619602099) (lf 6420241643651337650206) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832738445) (lf 765700456466169864) (lf 14832738445) (lf 14832738445)) (node (lf 16175112365) (lf 7453286321284087955464) (lf 16175112365) (lf 16175112365))) (node (node (lf 48932092846101) (lf 8043618164838932889616) (lf 801730900605157412) (lf 48932092846101)) (node (lf 1515577) (lf 6863008542915004121128) (lf 1515577) (lf 1515577)) (node (lf 119311307530389) (lf 945844442366623764) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 882782497476739084) (lf 2023543) (lf 2023543))) (node (node (lf 270365) (lf 7822239225953552613400) (lf 9076680883258471776298) (lf 270365)) (node (lf 4094074925) (lf 7896161321232462676012) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 141298653249578) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 9224173755661961019406) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 24741897609229) (lf 927836086473162780) (lf 9076897070334237114436) (lf 24741897609229)) (node (lf 117111747322053) (lf 9371900852629469298742) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 134151224066152) (lf 8523604047) (lf 8523604047)) (node (lf 3522861) (lf 7748515297854340235284) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 40134926082057) (lf 3457353) (lf 1107966880113295380) (lf 40134926082057)) (node (lf 11611185293) (lf 900819985864507420) (lf 9076743951245441122378) (lf 11611185293)) (node (lf 99135754527527676485877768) (lf 9371900854828492554298) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761889) (lf 9002650693891923230728) (lf 761889) (lf 761889))) (node (node (lf 97316510998665) (lf 756683904920027152) (lf 801725400765317146) (lf 97316510998665)) (node (lf 101716973740181) (lf 8043600158137004769310) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 765700456734605324) (lf 5436448841) (lf 5436448841)) (node (lf 139654084542638) (lf 1098953083654569992) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 49480036745243) (lf 900803493189877784) (lf 9224317882944665042980) (lf 49480036745243)) (node (lf 16711622809) (lf 8043735271623384268840) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 909815645750247450) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050111280234678) (lf 6051198666989325418510) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3154452519) (lf 9371864807339775852568) (lf 9224480015829785559082) (lf 3154452519)) (node (lf 4228243487) (lf 7822257255745224917044) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 1107983372787269665) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 9224317870850037137422) (lf 1056893) (lf 1056893)))) (node (node (node (lf 24740957921293) (lf 3539291) (lf 9224110709665224228886) (lf 24740957921293)) (node (lf 11745452175) (lf 1144016568389681180) (lf 11745452175) (lf 11745452175)) (node (lf 119860593524939) (lf 9372081006510169096264) (lf 119860593524939) (lf 119860593524939)) (node (lf 2105561) (lf 7231817306008113594376) (lf 2105561) (lf 2105561))) (node (node (lf 12080840853) (lf 6641539514444890226704) (lf 1125984577425817626) (lf 12080840853)) (node (lf 9002857885867424759956) (lf 7896125284738862252062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 50033618231379) (lf 725164211931660302) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 7748299120674179547148) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 9297870665461944008728) (lf 9002893904764476096550) (lf 85837127663781805736280084)) (node (lf 67623924949019) (lf 8855247897879028072492) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415255) (lf 909817289648668705) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 693632412638461966) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833158153) (lf 819741997224149020) (lf 9076707909254282559538) (lf 31338833158153)) (node (lf 516129) (lf 8043735278220454035508) (lf 516129) (lf 516129)) (node (lf 9224371956933029609626) (lf 111061479538758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 693635711173345300) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863553039) (lf 3506545) (lf 9224173760060007530518) (lf 43433863553039)) (node (lf 16174686383) (lf 1135023662652096540) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082829) (lf 9372081016405773746266) (lf 114912724082829) (lf 114912724082829)) (node (lf 974919) (lf 747672309632122888) (lf 974919) (lf 974919))) (node (node (lf 118208171548823) (lf 7895981161854204739600) (lf 9002758795676143108132) (lf 118208171548823)) (node (lf 135802102669479) (lf 7527046293573482151976) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995624981) (lf 738678859507204116) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028053) (lf 747674510937079820) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 105014032031895) (lf 7527055291976643887128) (lf 9224480013630762303526) (lf 105014032031895)) (node (lf 138001260044443) (lf 7822320301741961707564) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973385241) (lf 945847192018108454) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 765690006676520974) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 3087368235) (lf 900812289282998300) (lf 7748542345840383574084) (lf 3087368235)) (node (lf 1548465) (lf 8043681236124437119030) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 141304022384710) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 765693305211404308) (lf 3440927) (lf 3440927)))) (node (node (node (lf 927837191354318991) (lf 3359103) (lf 1098960780235964438) (lf 927837191354318991)) (node (lf 1089973376620331187) (lf 7600833264370896437278) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 52232104534087) (lf 88519813414920) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980418765) (lf 9076599799773481287688) (lf 16980418765) (lf 16980418765))) (node (node (lf 84628054252200188107194376) (lf 9298059812248247402512) (lf 882795693897973796) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 7896026211044618059816) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 1098966829697499156) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440148023) (lf 909804095509413900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319065) (lf 7527109335172172431384) (lf 1098971775351963690) (lf 1319065)) (node (lf 8389107757) (lf 8855419034664868462636) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 93465468026913) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664395965) (lf 9002893891570336563214) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11068316686594672508940) (lf 1135001672419213340) (lf 111057654333510) (lf 11068316686594672508940)) (node (lf 125358554284229) (lf 9372080996614564446262) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070927) (lf 141304022384744) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 9224254823753788719124) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 39585103151113) (lf 3457357) (lf 9224480003735157653524) (lf 39585103151113)) (node (lf 26941189349391) (lf 981884780365135900) (lf 9076897073632771997770) (lf 26941189349391)) (node (lf 114362699776136) (lf 8855419042361449857082) (lf 114362699776136) (lf 114362699776136)) (node (lf 1056849) (lf 6567707497755597504520) (lf 1056849) (lf 1056849))) (node (node (lf 7674638256168252850312) (lf 819734300642738192) (lf 9224173762259030786074) (lf 7674638256168252850312)) (node (lf 134702859460787) (lf 7822257243650597011486) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965201) (lf 88520081850380) (lf 7583965201) (lf 7583965201)) (node (lf 1657395039200477232) (lf 9224470989938833129480) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 12483543195) (lf 963853888912588824) (lf 7231889380094826070054) (lf 12483543195)) (node (lf 33539064487963) (lf 9371927866530652176424) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641470487) (lf 88521021653018) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445145505848) (lf 7453151216593801478158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059377319) (lf 9298113859841822457880) (lf 882803390479368242) (lf 100617059377319)) (node (lf 12819325103) (lf 7822320306140008218676) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 945863679390810145) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105597) (lf 9076897040647423164430) (lf 2105597) (lf 2105597)))) (node (node (node (lf 24191134990349) (lf 3473761) (lf 7453250300183650320406) (lf 24191134990349)) (node (lf 3288719405) (lf 981894675969933340) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 9445732885817342951584) (lf 9076491713382424199176) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 116560313385109) (lf 7600770206279531741200) (lf 9076743924857162055706) (lf 116560313385109)) (node (lf 34638307680279) (lf 9371864810638310735902) (lf 34638307680279) (lf 34638307680279)) (node (lf 6040502355) (lf 801729253887852558) (lf 6040502355) (lf 6040502355)) (node (lf 2007157) (lf 675616916899020812) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 7527028270378879615000) (lf 945847186716409894) (lf 17044242358287)) (node (lf 103916399648923) (lf 7527091331768779194412) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917878962176150) (lf 1107975676205760545) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69277487677498) (lf 6272631653468280750094) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 89464347826477860678565896) (lf 927828389891653660) (lf 9076743938051301589042) (lf 89464347826477860678565896)) (node (lf 466993) (lf 9298122882434240004148) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 6979895329) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 7231862348601457147924) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42884040622095) (lf 3424633) (lf 9002893895968383074326) (lf 42884040622095)) (node (lf 11879653521) (lf 1135024762163740700) (lf 11879653521) (lf 11879653521)) (node (lf 14832738507) (lf 137449759055994) (lf 14832738507) (lf 14832738507)) (node (lf 8121098345) (lf 765686708141637640) (lf 8121098345) (lf 8121098345))) (node (node (lf 12282224791) (lf 9371720687753653223440) (lf 765702101304426532) (lf 12282224791)) (node (lf 135801968418983) (lf 7527055300772736909352) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610181) (lf 1157518572655034388) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 7748398199865981878284) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122608365592731) (lf 7527082313574408159256) (lf 7748434245155675324458) (lf 122608365592731)) (node (lf 9224227824150619963546) (lf 9150485875051465343020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384981) (lf 141298385092646) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084829) (lf 9002776797980024717326) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 102266259734699) (lf 963862685005709340) (lf 9224281871739832057924) (lf 102266259734699)) (node (lf 1515681) (lf 7822338321638029361206) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1107996569813041226) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 9002776801278559600660) (lf 3424553) (lf 3424553)))) (node (node (node (lf 44531361898509) (lf 3473791) (lf 9224480004834669281302) (lf 44531361898509)) (node (lf 1482805) (lf 7527055295275178770462) (lf 1482805) (lf 1482805)) (node (lf 12322848423588720590862) (lf 945844441561317384) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138554573095116) (lf 9002893888271801679880) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 101715094446217) (lf 9150503874056812068880) (lf 945846087204782116) (lf 101715094446217)) (node (lf 3825541145) (lf 8043618178033072422952) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 88520752939030) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775538391) (lf 1107962482066505740) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 2953117733) (lf 9371783742546483036184) (lf 909820590197129258) (lf 2953117733)) (node (lf 16980091067) (lf 8043618181331607306286) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195859) (lf 1107978977626996778) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243728991) (lf 78072305467406) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11879686315) (lf 927837185984806940) (lf 115455700910150) (lf 11879686315)) (node (lf 5839069255) (lf 9298059835337991585850) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 6272523563778688778248) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 1098959680724058132) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee91d939d1aa6194c6af539d8cb619546e2523d8d6a48f43885397827e4e5a9cdc5ab08794e663cf879d0b521d4a9cbc58b15914e562c6843097d314a41628be8a7272d2c9c8c9e900722332471c8e311f2016445e538f80aa015c54048f394fa23ca9c6c13f00c14d660b780a705fe03da3e2c0f7082e4d643e246e18026092401b93388da31b443708642a717096c04e44218966098c04f441f883e18d42104b8189422e029c4c4a90baa18fa350c79b0d414e1e0bb80d702d14e16258809ca707091434f53818f3e0c4436c872aa6ff0f8c14a821aa6fb0de43b4537b8c8e0fd29bcc5610bfa128c31f537787ce125c228532d82da123c02c88078c464cb40a9439186e61e5c11f8391100e4da29bac1130e6e099c84f537382de0dac0888136a6e319f4992536f8aa20314079536d82e600e42e7813aa6d705bc1ba803702754da63cb85c90d8a1daa9b3c28705163f8a9b2c6ad09f2132a9b1c3030aba1ed631187b501e54d862b28104a6bf1ac43aa535d8002108a118c23103c94d6e22e8048a6b3204440d5357814e172c99147b790861eda9aac24f093e0232226c5c108994d4e2608120a6a316ac21d534f83ce0132998c50707ed494632692508f5317443d49330a68717441bc93428f9f210c3e7534d8d52190a403c86b100d4d2e32586428fbb1f745348a37022627323eed34b1556043c61247ab8f561f72930c665060249829a5c111021a2b4246fc33903b122ce9a588b3007a237a9a5c039007627e29a3c16f268d4d262aa816f0606029c9a3c0f70f9204da9a2c07108794d0e09b87a98f9e1ea4439876aa683193c1fc533f8c9e0fda99ec1710ba2029499853158f421e7416f93148fc321543f0532382e24c8a99dc3c901ea20243dfc8610f7d4bd640483c88f471e8c97a533982e203dc04893378f7e21843d9480190ce0b3c3d588008ffb21e43fe533582de043c2f392c9a59204e23e1c8430f854cce06e9282a6630de409d53118d864c42997c6450d014cb63e98838a657188c3dac7bf10c220f23d3c7a70f694ca635984ca8fa721e43e953278052034c94153258c8e0fe2991c0f70f9204ea990c64d03214c7e158864d016e009c0c8531d8a0e4c4a3dcc7ab0f714c6e00182e6a633073c98bc00503951f263e4886d0f79214e3d38852902f218c376c855102d1ba637686410dd14c5635a87108fcb1eac3f253138c960fe2351c24f093e1a8a988c3730ed521ae436886aa61f1aec321530d8d5a190a985c7ab0f894c260039282a60f1aec13e53058d720d5413e530386aa047a980c28b03054bfe2c384bca5fb1e8c3ce8690a5f71e74301863e87230e4417883c893ef17142f092f6839309640c281c886ef0ddc1b6836913ed0dde4f4837714691bde2a7879905ee0e4437b92f987921c7c3d28808a5ef4b2409d52f58f3a1a4a979c6b504f94b1631192c509d121de3ca85bf0e72188c43b8780a5e3188c9348877a56a20e23d6c7ad10ee49a2977c253033e0732976d2b724d54bae43b887910d14b4e1d292d2955b2ab42d952e98c9e0642973c6b904f13ae632a8eb8a5b3128c2fb92df25b218fc21992e58ace0fe2971c62b0c5a0f8a970c3ef0bb211c296fc5d30baa0fe296ec80707914b6e1098192a5b3128c2454b818866122a556c4c709921adc2db4a7d955a015c02a8a7c955b2ab40298b80a56f4adc1e452d785ce0bb496ac6b504f54b4e95d827b0d6a068c17652d1a56a1f1a967c33504d94b362a792c8a5971eac42252bb833e0b9a42fc39525751e963d2885ea593188c3e4886d10754b1e2df92c6a52f4a5c09947e790da1f9a963c5e1258d0a361c4828ca58f152c25b862309ca4b1641d882790da209a420c7a91082188a961c4a308454af61bb92bca583189c24552bf830a073a95ec5cd03f211443f688219086208295dc2f10df64ae61e49269256f201495ac87910ed445e88b8589221d4ace0078422851b0d9c178826707924acc14647f790da1fda959c7f710da201a958c56d0e594abe1a582d9255b1ae413e52ab8c9e064a649cc9319220f8a954c2930f961fe643087f8a54f1ac432152a5830a4a8e1c082b4a5431914321529f842e011a081c177020505860ba8160a53b159c254929b87de109294ccfdd0ca63f5a94bc7cf07921ea4406478b84721e2c34c4cdb99b2336c1f152958f161a4a6a3cd451a8e0f8a949c78b0ea94a4610e81a6a51f0c2405b528d854e070c0c85289816e4a2405e528b86264a262b59282a50f0a8405b4cdf99ba337c1f152858c8e190a083c1770ade041a941c177020d4a0623c91cca4ff05d41d08160a4fb1ae493a527b8d6249d2933c37924cd1e163ca85eb0f0949e635c8642a4ef0d4c0f252758c9e190a939c7870e2d1136214844ca4e31e1c348526f903e21543e6526d887e10ba935c7950bde1e12934c7950f09499e3cb85d1079204ec403926590da1f22931c79b24c31a841e4885310aa202a92fc4f70995497635984cca4b7080c02352598c9a190a92bc6b50c85495635a8278905b21e4416482590f22092929c64f0542064a928c2b10325493e11081daa49b04fc08d524b8d6e190a924c45d07f1491e0948118a48b14543875243825202ca920c28704d548fe27b80bca47b1c3c170853ea4771e8c3ce82330d2548e624d824d0cce1a8291bc19f0395) (ReplayFast.packedGroup 6 0x12412d809ea84702f405c830f25054fde82784d9209101ce0399422a75301cc9d453c180e64fda9c4c07327814de60399388a68701cc9bc52d980e64d0a31fc07325b10f8e039863e86c701cc1f1436186c20f2c1b141ff83fe0782a2fc51508054b269648ace946b043c51a545d8d761332a2dc39b0f0551664e180c3123d26de4db80c51225515e95a8782a8ab03145f0545394962ae40868c06a8a316b4090544f969627b40868a7494e726c453c811114e551361ab81e2a89704e49ced2e10f4e1f329ccc3030aba1c7c350886390a6218a9afc6bb04f54c5619c81daa5fb0b0413452c998460434533523b8b1212f26fbc7a5107537ce26c83ea9baf10fc0274dcf8aea1cf26e2c27f01792a865508a8f018e24aa555c7331555365622e84389b171bbc3c04d6f80724b226afc16f06ea00f496447a3829e1eac311463b838a063a315c28b03010f4e105847080e70f4c3d1863b0c564bf4039848a9aa71aa4950463786ae4e8a1edc87f0d3d0f4e6af923b07b60f4c6a98dc51bee195c9cc8df30c6e4d7c9ce83589aa748ec1ed83d30ca219543298dcf1aa6375c9af939d262a0d626afcd6f0f4608746c58dc50cae196c6f98d5f262a35ec6ca4d8b8ca219543298dcf1aa64c546c58d7b866a076a6b7d23b1ade194c6bd53998d6e4e62a24c6ab2541511e10581e0a88b1924321544390d620e2a20c587097d50fe1ab81e4a87b10cc2d8543b86a20792a1cc65b1a8d21fe429887ea86f118c21c543586161cb2a19c173107a20ec3d387bf011e0efc07b54318ba616daa13c6b9284d50be0188313021150b635b85ad0995340e6818d0107c550ae43592dca853149425d5427854209eaa12c5ad27e1508e1c0825107c532966528ca307c5347668e8d1b07c54a5611c92948dc71aac3718758a843136436542c3858609a2a0fc4d91fa150762b58104a8373d942058e0ca83304f40685417881638ea95bd2b70f0550561518278a827133ca08c5750979503e29282c52791503632b940b8ca24402a04c21d2719501e185872aa80b0b1413654038ca247faa00c57509964ffe26783eca7fb13cc26553fb8ca243529fcc64b09ea0fe29fbc5970b4218fa9fac64b07e94fce27a84c8a7e31adc26653ef8126011a9d4c125024202e405e8345069e05d49d453ed86aa04929f5c40507e14fa626e84baa7cf162421853e5801641629f1c2c527554f861fc93df899e12f29eec303101d4f6e0d7817ea7b3018c0698168a7af1f6c1e453d5887e133c1fc52cb8cb24b2a9e9c2bb04f94f4611081d6a79f4dfc3c153cd887e133c9a053cb882638e29e4c0e9019d4f1e1628268a7830d149e042a98552070c99053c5851209a29e1c4ad013d4f061a783e2a77f0ab40c953bd8e82190a9ddc3a702d14ee613f826aa76f0a949bb53b5835205fa9d9c1bb02fd4d5e0ec818306364d5a9d8c0051d094ebe26d84baa75b01ec02053ab850e09a29d4c30f07c50b7616e9304a74f002c834534b8d564d2a9c5c333270f09ac0ec827f03ce064a9c2c4d909754cb61cb932ca70703e405c537f908222029bec2250fe6202a9bbc6b906aa09ea9b7c6c504d549663559258a6c704f409353598b1212fa9abc27f04f54d2634f926190a620f23e2c55b0f8909361269260a6870e049bf52f782de4bda94bc16f252d27de0b789f690ef0e3c43b46e1893a1b8299ac17126c51ea60b787a8a623171499a52d3860e4b4a95dc55726ad499e2e5934890f305bc9a1486d82de499a430c55726b121563cd9382909b05c49b7484b8b8e4dda424c79726f9210e3cc931090230c1c95d47218f321c8238fc7990e3d04e60b78138826f05bc09b413382de04ca09ac16f026904ee0b7813a8f031e543c047838f2a1e0a044c1730111022e0b9808a8e3b1e6438e47658f2e1d92048c173012102360b9808c8d3b1e6c34e40f782e203da078c17101e103ce0b880f281eb05c407a47678f2e1d9a3b5c7970ed51d8e3cb87628ed31e5c3b4469f8f361a7a401c81110051fd640887f48fdf20443f747d190221f4241ac8431069206642188188fb7210c3ed484590aa211240fc855103d1fce42a87f28fd721543f5483f90c220fa417c861105d20a64308828902b218440a47ff90c21ffa419c86d10652076436881c908f21e4423483190f220c232ec84d0cb9211e423865c908b212c32e483f90921972311c8450c4520f641f8622907720f431148399076188a406c8390c450f2640683c89017202c1e4414f82da053a0a8c16d02a1023e0b9808e82a705b40a952b18c024e1a5c0c5f717011e863d092b0a6e705e49c5536982f24e129b0c17726c14d561b99368a5c305cc9aa52a58b8a4dca351c79b0d45072618681c8a47312a4970479f861a4a92050c1790141027e0bc809e813b05e404e416982ea05a20b2c17502c91e763cd9238821305dc084410582ee0412397c7a10e5d1cb63d0872c8e571e8439547298f421ca2393c7a10e4d058e0ba816282cf05d40b347938f3a1e4a3bdc79f0ef510860bc84209adf48ec6b74809837a0f2440487df90c21f7a965c6570ca24502407c3c90c464b2c4074805900a0f229d2c3c91022203a3f8c8790fe148f619b873e8c6f1e843ce86370c5648f29d1c20b03c54d7e3cf879d26bd4e8603d805ea73f15d421d539d8f3e1e742d786b10ea5)) (q (ReplayFast.packedGroup 6 0x31ac002953eaa5f0bfca9755d183ce078aaa3d54707d14be6181855d25f12b463288d1e95572aac39b873515a12aae5558aa2ab6b4c2c3dc95b4ab9f0e6c1cb87dd0d162dfaae6cc0f0d1a2dfaa2dc5f328b5572e007801125de2bfa533ca67093e093c40783c9025a04c43db87c325c204fc0794a67849e299aae4c24f0aba0c0c1bc95c914cf05240a3814307921edc3e18a66ab930de42e8849f049e1574181880f0c4605140a087b925c204a499a55c782ea2a8c1cd83930fba56e45e755c58f861edc2ad95b6ab8718e40ba82ff05f629b454686df29011d9e31c83df02ea220c43a87810dde1cac35f86d70ecd570631c83df0e061cb2adfc17507120e3c54b95b90fb956f631c83df0e5956ee42986a2ab7318e41ef87050e591d9e3b38aceab6f004c24e95b581ee04a4048552f8022092ca9780f6ab671bc43c055b18dbe2952ad7c7fd059956b6417852eab5705d408981110e6e272aad4c17902ea22e41278aa4946705d4553810f146528d60ba8a34ab4f05e40ba88b9093e12545528689153924ae0ba8177122a043c4954a67a5c204a40794a6582f205ac0bb8a2f14ce2994456892114c60c9c19887970606093c24f93a510b21a7a566ca65021a2b32ad2c10d0ba22b3a49ac17502ee24d408689209bef1e64181855d1bee1c7a9ebc0c305ea4f5c0a955a382ea1ce439a92c8955305d43998a35946a2aa2ad0c2df0d6a09e435a82df0f0e1c4493983110ac6190c36e872ea99f1e1c38894cf24e5567e18282eca7d314849f450f99f7e3f1426d90f89f7f136426e8fbe867f0cfc13d559d867a09eaacdc1ef02fd26ee0b7817302da225401689ba9b2f0c3c05a856b021134fe6cb82871a7d5666071860102c9565e2a685e90c45565618886df0e5d564e12d80a08a0315ac28444fb89f614041f1559188b610eaac7c23703c95636358875aab1710ec250843cab131aac3b68758ab0f4ac42b280d7079a0412ac2c6ad288902ce059811104d5560e26780bcab030d440f1557f8c0e1e4aabec27b060a09f221bc45d086d55ee1429579830609ac0f395778636078aa6ec64929b952ce1ce819329664c82a4ac4a10d6e518c35b93f1292a132aabac4db097955ce2778535098d0d2e1a582db04f955c6a3b85f7087555be1ab811eaadb05dc4a380a713c955ae6e086551a9d356e329865b1ab555a61519320aacf102464f5565863609aaab1c2330d29558632b8cfea75f14949d7555f8a4a12faaaec65b2ab7195c6b0555989b233daaabc17507b20f44a50555582f205d411b9553891201daaa8ccc90b5632daaa7c65b1975553618d811eaa9702dc67746db89921b6c38755498cb63422aa3cd13081631aaaa2c179008d550e0bc8048aa830a14135553f9a1254f632d8d12aa771acc321551daa3a3252a1cc3df07b20f841e894391ad554e632d8db6aa6f04dc0a787d30f8d54d61ef83d907c20f4465284db193554ce68995318cae348aa97c7bf25e954b61d883b32a5751c409d55298be60e6c0a8552783ce060aa92c6af04f1548e1c583c8aa430fac0548180aa3f029c1f5551d8cb6327aa8dc413081231daa8cc6b906821d52a79c4a729e5545e320838107061a1aa8ac2170325544e2c584beaa23055408f550f9182030c448533788f210b22a3c3030aba03d499b808e8a87151c3138542aa1b1104221883aa5df0c1c977471d86061c72a85c60702d149fe35d950d04fa49fc1d081670a76542aa86c6bb074e52bc0b3950b8bf61332a84c58b0979541e10a820f06c55416106821306c5540e3b68754a6e34dc43745501891210e2a7fc523097553f626780b8a9f7118c10b804aa9f31a34a7bc20503c153d6326934ca9e70954036809ca9e310241f454ef875a0e8c0f254ed8ada15a499f54eb874a0e740f254e987521e4aa73c4390c9e4d0421d83f50ace17dc2e984a307c552e62fa94b8a9cb11141f454e3840a192434354dd83c607840c7819329b60deca6e54e18d521cb2a6fc1e303c253761cf825306c5536e0c9830d031d536620983e8a9af157c2a2401d80f60072a6ad1a90816467aa69c5d907c553463888717299f158c39754cd88160fa2a65c315039d5326074801ea98f161c21854c58bee17f426654c388120faaa60c5a927e152fe0f2837d03c152f6113825d03c152ee11981e0a97315849bc54b7846650faa1ac30b286a1cbc38092a0a96b175423854b3860e0962a58c1e504b20782a57c3a701c652b63008168a95708cca5494970742002c0b454a98c0a181c34c425984b20df41b154a789c20faaa52c17506a2047a943c177250d528e28492510a1552861ad811ea93f00246c3865b1a9152760bb80b8933305e40ba81771332224402a8932a9371aec26454998d021a0c1c185dd0ef5525e11981e4a92b157ca49c5fd07c552463c3870ea91f1ae413d548d874217ec08e8164a9170c2c39754898e0e501aa43c5630e5952162af84c10a81520e29e86b30991520618a872ea8ff02942a880f2a8fb174443592650fce1da409c833903ed51ee06a8104826b00e409a54798bfe0ea43868792a8ef116c21c5475a8ea00e401e88cea8eb27ac01d88a2a8e715c408254718f9203caa37c5710e5d51b649d8ae7014e274aa35c5a9087551a61199446a8cf11b41fa546583c20e7c0f154638baa17642655461809a) (q (ReplayFast.packedGroup 6 0x24d40b583d90c6604b430586130aa2155c2ae8ac9158a2b34ae095c30fba4e943b387312b461b5c3bd412d82ea577c097810d126a04b417a830305f62a5c5668a8d2b721f7409892c92b4a568c4248869256a05142f58ac90e0e56f20a2c7810dde56f2098c63907b218cc9c086d92b1a1dea096c17902ea577c097810d11860dac49a863902d618f440593a525ba0f2440f885310ea49943e195c5156204c40a28149101e173c09685cb28a603dc3618ac48293577c097810d02ea05e4461836b0c121a7c531814925921da455586890d164e3c560414982f205d4aef812f021a230c49a86730ce229cc55c803726d6547c228414582d604bc1b592dd0262202c42987a702f205d4aef810d1186023401b803914e6514c33a95db14c504c60bc81752bbe04bc08688c306d6126424f945314c619c433a92c914e600dca3e412fabbe0f7c0bc817502d60f440bb8aa312fa23bc097861b15fe2b343cc855d028a1914ac495f50fba0e6c2f98a67183e04c4607868d16fe354c321824300a61abc40593d70fe62a3c112819505d104c60b595df02ea2a8c0bc88ef02ee25f457f8acd0f32157430d812f028a1914ac495f50fba0e6c5338c1f0be6052424a8055026209245a786732592174442088730ed504c6405880f0f4e04c4046414582ee25f457f8acd0aba1e6430d812f02f223bc0ba8aa32bbe05ac5fe8c1f049e127c533814502820e5c1c9854716fe572c5474bfd82ea2a8caef95cf15fe2b343cc861b029204bc0bc88ef02d62ff49d295c910ea2d3c01b8cad009e19c49648c078ba21daa5fec17712fa2bfc566855d0f320524097817911de05d455195df02d609241218b4f16fe57fc33a868b2592301c3ee85d10ed612642f9944295ff18e41ef872f10db1914af7461b829204bc0bc88ef02ee25f40ba8aa32bbe05ac1e182f506060bec5478acd173656e43ee85f30c361b6436f92c9182617442ab80a70ed61ea44398037007221045a79453093e19d460f461b82ee25f41818acd05ea2a3c31c948a829305dc4be86390d7e052417a8303151e522c566414987b218cc35f814918461dec0bb897d0c72186c05180a71826144c28686c18c8e492a30dc17911de57345a78249025e05dc4be95df02d61b0430d86130aba4dac56687cf2b8e0f22360c17911de57345a78037049205dc4be95df0c7205d431e86e117fa1b0430a85cf0b964ce4a298c130d87003c94d46c182f223bc0bb897d2b9a2d3c01b82490d7e04bc0ba8aa32bbe18e40b5936b26461f2c3e780110f7e2bfc079948102822b343cc83c8829305e447795cd169e00dc124817712fa05d455195df0ba24af4566855d06060524051886d028254b20a4d2bd159a1b0460986c3173605dc4be8303029205e447795cd169e00dc12486bf025e577c31c83df07b218cc15c851302f60fbc0fc8bfd2b8a1fb295ec6bf0c720f7c39741498d7e18e41ef8c072c0205e447784992b9a2d3c01b82490d7e04bc0bb897d02ea2a8caef863907be0f6431986c30d8215741818b9b1826052405182b90a2605ec1f292bc829317443cb886d02924bdaae6c6bf025e05e4477817712fa05d455195df0c720f7c1ec95ff25921e5c2e895c9077e092c1278aff183e1cbc33a8acd180e1b0c2ae849900722e6c0c282b9014604ec97b87cb02861efc07955c9abfe4b240bc88ef02ea2a8cae48c1f0cea301c24c80392c061e9c046805300aa5732b01c17911de57fc96495c9183e19d460380390cde04bc0bb897d0c720f7c1ec86330f9a4db499e80a3014e2e6c15b8c13261e1432ae4c79702f223bc0bb897d02ea2a8caef863907be05acae496018e5e2b32affc12f02f223bc0bb897d07b218cc339867d0ef619e460f8c070072173caff87cd0276028cb0080a5173558061ef83d924f20adaaffc17911de127c12795fd90a61a7a097d5df07720eec1ba812f06e204ac1bc8b4f1736308c3398c1f2bfa05e4477849f02ee25f431c93390aae15746099595159957f65a78b9b02f223bc0bb897d07be0f840078011257e2bfaafdc82909d157e63b58499288557de0bc88ad145e577c124824f13ea19cc53155f58c5a0f449a68792abe719c455455f1893e498693086a2903b126401c8839103a113a3b1d5df2be224acac486bf02f205d40b58177114226e461085e70fba1e543b186d70db202fc5158a050b7e155c17d80a919f616342c58ceb09ce5764415882719124c2c41c808501ed1d8e0ba89b90736179c51a8aa90b8657cc3b155f1ab121afcaef81750222044c61087dd0e7217941c795f113960db43b295f3a8ae21a2af8c17502ee242436b86d9017e27044da8acb815233ea3fbc1752bbe562461087dd138a0e3449a86bf02d60c9cad183370dae1b6452a8a0f05f602a496e87f70521298e0ba8a63021a2b2aaf7d34d2b79308631683d11aa61e4a566d5df159a3082964d5df02ea4b22af6c38f0f0157ae31c83df07b218cc05180a7014a0adc2868b96abd304345074acd82ea2b32547d5df02ea2f3c547810f1429579e3c3875aa77b19dc9de55e58d1e1d5aaf1c21d00ed57860bc88d9007227d2aefc17502465756aea8d1e859f030c17a82ceabbb122421e55db849e1a7a9a4c24f093e4d229eec55d27b95766231843aabaf030ca9b55d58ca6344aae9c0131691554e10e9552aa7f) (ReplayFast.packedGroup 6 0xf7c0bc8089145e22b40978249049e27d4531866f01022b34397812da69a1cb2040c089025e577c5178179115a093c53180812bee4b2412489f50cea292c2e684990cde092c4f0824314020efc1e38175138a05dc490816b07a2157409680f50182030c0a18a1f1082204443988430d86283a096c089025e57dc9648179115a09244fa95df145e093c53186751496173424c83bb078e05d44e2816b0f7a1efc435883b0ed217c40968a50826304fc0a3932b01e902060bc88ad049627841218a01049227d41ef83e1001e020c04081cf039a085c11d8c86825f05d404489c502ee24840bc88ad145e577c1ef83e1028a04bc09f805300aa2804528868f03920ee41b4836713ea283c0988acd0aba054c07a800f00224afc4f04153811204bc0ba89c502f222b40298a0100aa29443478a2f2bbe1f740a98147071a515c3dd41c982ea577c0448145025e27140bc88ad00a6280402a8a510d1e1f743ca8153028e04fc517838d02ee248431c83df02d607242a38acd07b6201497a92b50f7e1e0407a86ef0aae1cac36b8a548a8f1574181933a8393054c0448175138a05e4456812f2bbe051c0a28a2f071a05dc49083df02d60f84007801113c2151c56687990606201497a92b50f4a1d943c187670fb9054e0448175138a577c0a28a2f071a05dc490816b07b218cc0a9412f828a022451795df02ea27141c68177124205ac1ec8633025e054e39883270ef61afc32295f50fba1e543fb8acd0aba0c0c97a87a50c3d04be0448a2f2bbe05dc4908179115a04bc007801113c2054c1b4832306ce27d40bf8a0f0392061465c82311a51054e0bb8089124205140bc88ad025e00444f08547159a0c0c3cc8a2f02ea2714007838d07be05ac1f083c925ea1f6c3d2876502a61d9e3a09445039d054e0448a2f02ea27141c681771242577c1ef816b07a21f74ac6875b0be61ae40a993d701820bac50f476582ee022449089e10a8e2b34181855d07b218cc3bd86bf0c3f1c7432887208a8f05dc04489210c725204ac486d90dae283c52a80bf159504be0a2812f011228bc0ba89c5071a05e4456863907be05ac04787b70c3e151c566872b07b64e04ac48a0f18be0d9c1e4454782f20224456812f011e1edc0a28a2f02ea27141c6817712420f7c0b583d10f320c0c2a383c90182030c1b48367143e27d450782eb0cf21b0e13886428c3f05e404488ad025e023c3d792b50f6e28bc0ba89c5071a05dc49095df0dde187c5668547018603140a18a1f14b61e0438687dc8c3f05140448a2f02ea27141c6816b07b6187c1e4836906ce27d4507867902621bf4321461f811228bcaef81750f361e5462f8a630fba1d0430dc66b0c850f6e0bb808912420bd417d8a1f141e56e40984145825e022451795df02ea27141c68179115a4b240a286090b9a1724a298a550c36187c3ee875707b61d9404787af0d864ad46c5476582ee24840bc88ad002628fc1f4875f87de36c2361c1450c36022451792c906da1e5c0ba89c5071a05dc490863907be05ac3d887b710d60f243b283030d7e1cac56643db811205d44e28179115a015452880531402577c30f87dd028a186c0978a2f0d1a516c1ed8a628c3f05d404489c502f222b43618a510c3e014c3478a008c3f022496481450b9229540ba95df0b9a514c3048a2f06da1e5c09789c5071a05dc4908179115a05ac30f46c381124b240a285c914aa05d4aef85cd28a61824517836d0f2e04bc4e2838d02ee24840bc88ad02d6015430fd3d7143e56e4566830310161e9c047800f00264a7451f461ba59205d404489c502f222b451795df0c5a0f4439883390e6a1d7c09687dd14a21e4c02a8d53199a35f41d9c23700ed05160448a2f25920db43cb812f02ea27141c68177124205e445695df02d6051439a87dd025a294402a85f127ae4f7450f95b9159904b6398862d07a205d4aef92c9011228bc39a87dd0f2618e41ef812d1aa61cbc5324145811228bc1b68797025e05d44e2838d02ee2484aef863907be05ac3b4886910e621d495a93a505ea0c0c17d8a1f159a283cadc87dd0be61e0442086ef0aae56c4395412f811228bc0ba89c5071a05dc4908179115a577c31c816b0c3e185424c849f092a514c5318a510cea19c49648377025a1da443a93a505ea0c0c50f9435159904b6aef81750e6a023634487dc8113577c0bc8175025e24d408688c3028a186c09683b306620e2cadf8acd0aba023496495a5109221bc43888750f7e1e9c36180f72b6a03d40948495271a0222361d5df025e04340ba8179118624d40a2861b025a0e2c54083890d862a5a046d5df025e24d408681450c3604b4adf8acd0aba05d41c787dd07162a041c48a97065e05e4461836b02d61a2c531849f0ece29cc33e8ab90072173c3f988570f6e2084420808d089e11ec3478ac08fe705e40ba88c3093e576a3b3c49f006e07dc3f687b701221b0e007801125de29b230dc17902ea577c097810d11861e6c3cb8a63159e19c43398ab9009e00e462c414582f205d4aef812f021a230c121824f1502298c345814482931ac43ac414582f205d4aef812f021a230c1278a63049229cc33a8ab9007219ccad292c90cde0dac49a83df07b21d5c5558849196221cc9d182170f9e36049b6933d0666190c0518a8d1b321abc15c412d82ea577c097810d06d6)))) (q (q (ReplayFast.packedGroup 6 0x1f7411d82c90fde0cbc1da8179112a05ac046883d10a60ddc4de839b039229ca1cdc03b03ed0dde046817506ed08ee0ba83d90c66170c2e085bf139626f44e093bd0da21dea0a0c1752bbe02240408087022205dc08989090aba05e444a87990282216411d8a7306d2092416486150b8617044e589bd06ef19c434f89c6859321d40ba816b0c461da404689ca847705e40ba889502d608ec3118499093e26f433a89c6847705d411d41418112577c0408087022205d40bb811312120c0c0bc88950f3205ac0a38a73028208ee2e185c1139619f44de4141abbe05d40408087022605ac0448799022205e444a817712120c0c0a38a730aba05044e581c98ce64d244e3414786d209249d241418112577c0408087022205d40bb811312120c0c2ae8179112a1e640b5836d0ed24e94439824f049221044e38a73093219d44de41318112577c0408087022205d40bb811312120c0c2ae8179112a1e640b587390bca0e3c09889cb0b860db43b4887310ea21049d28499093e09244de89c70cea29ca098c087071e02042f287390112577c088817502ee044c484830302f222543cc816b026217044de86710cfa271c539824f06d24ada098d5df0102021c0888113011a0e3c2f28739011205d40bb89090aba1e640b5880d256a56ca046c17902ea225424c849f137a19c44e3408781121e6404095df02f205d40b5892b0aba0c0c04686bf0c8a5624043810f0b8a22e4afa87dd0bca04c4009849d02a6051c42083bb049221cc3b58a730ce628d2098c08102ea577c04686452b12021c08795f50fba17940bc88b90b8a1afc044892b0aba1e640b5813109322104432814082630204aef8087021e05d404686452b1257d43ee85e502f222e42e286bf011224ac181855d0f322a6c09881470cea29cc1ba80372646029454292bb0c861b4c54f414782ea05e445c816b154a56a424f8146828703dc27488270f7904c60ba8a9b1532157431c863d001e0fa40a1842510ba0fbc4138a9f014e13a2043c08d2b12577c040892b02f222840988013144a021c2e085bf0af6289c1f4875f1455021e04095df02ea26e40bc88a11256023432295892bea1f741cd85e70d7e0224181855d0f3205ac043814310ca219c42093a50932127c5138a310cea19c41bb41438aba0506378871c810f05e445095df010224ac098801113aa05d44dc808d0c8a5624afa87dd0736179c044855d0f3205ac12782490486021c51889e913f6203442086730ffa21cc51a8843028104c60ba95df011a1914ac495f50fba02044dc85e702f2228435f808912560c0c2ae879902d6050c0e48a3102620eec12489e90cea19cc51395f9146904c60b5892b02f222840ba89b90bce0724518839b0262126411d95f3144d0726127849f0261050eaef808d2b1202042e085bf0af215ec5138de108b60fb46d8408d8102577c0a1810f125607242e085bf14560b24aef80810392050c08785c1144e16fc515817911420234518849f049e022449583030aba0f6c09f80f52bfa1f02164c2c9144d0f6e0bc88a1093e093c181855d0c7218cc04787b30f6e1efc42b80f70d46028c331851307de2892164c179114218e431e800f00264a6c51241c982f20204aef8143021e22840468a310bce0224495855d0f3205ac32f95f082830204aef808912560c0c1ef83e1001e07349778195151e030c13582c8811b05e404095df0286043c45085e7011224ac181855d0f3205d40b58541011a27540a08623107a21043dc930b103e21cc22889e904920f6c5138671039228d41bb8733101e1f741cb868b13f511462a0892b060615741ef83d907c219cc51a8843140a061415c80a301ee003c0e743db82f2228431c863d049200ec0488451001e004c1f28425144907262a086750ce20ddc3b48a3482830204aef8143021e05e4450808912560c0c3cc8175093212545138a290cea27a434482490fba0e6c0e4823a811b577c040810f0a8205e445085e7011224ac181855d0f3205d40b583db093212545138a290ce228d40a08733011905060878179114205ac49585e70a820f6c24c8a270ce228d433a83770022092c11d8769028221bc3df80f48a83170c2e08a350ce2289a1edc011049604c609886230f72023a11dc179114205ac30a8499144e19d43388377146a4e9443a8768828705d40bc88b92bbe050cad48249048629cc53d867515361264345823a828702040ba89b90b8a05e445c80892bbe24ac181879902d6050c3ee81c90476126424f849515362a9454e86750ce21a345398a3514f60dd43b48399285508eeaef808102ea1f740e485e513721714044892b0aba1e6431c862d07be05ac1ec863307a205dc4208873109228d43bd958d0eb61ae435b95eb266a03041758541154107261ec86330e621dec5544153802612740a3d5b50c45050e04081751372171404495df12560c0c2ae8799028e05d44dc8179117218e40b5863d2b4e188c3dc930b2b6a56dc0a1414782ea577c040892b011218342f18a9d0d122a940ba89b902f222e4181855d0c7218f4aed885710b25714ada8143a5662a62044c0812bbe18e41ef81750112043c0888aa702861cba0a2c6ef0e59050e04495df01020444087817510da2a9a044c0812bbe18e41ef80890ec61cba097c7392bd902260ba8a3302262722040d5df0c72) (ReplayFast.packedGroup 6 0x573ab1dc62702d158e623c938cac6f191483b40ad82de05c405656358c8a4542b19c0091f9d58c641484e6ac5f1914912562d8c8a4862b15c653229158a63c389d4ac4f194c8bf43fd87fa0fa2877c65321dd589618d958eabe304fcaf85623a44a1934888562189c22ac2b0fc1ef03055876322864723c5426e329909aac370904404561989b253fab0bc28b24853f7e26d8fdeac2b136c26c9014ab871924ae1561387da10fca08843aac2319248194f499e92193c7ba560fa1c6193c8b54875a61621d2b06c4dd29fd530e26c94c29fbf13647ef560b89b62a5ab04c65322d5581e1448aa8ac0b194c8dd56038ca6424ab00c653231957fe32990bcabfb194c8c355f9887e4ffaafbc6531f9d57d60e6818aabe7194c8a855f18a520342af7c0e7019557b628480beabd7194c87b55e98b5e10f2aefc2850301576e3299110ab9f19148f455cd8cb6194c89a55cb8cae47aaae4d0150c963fc2ae3c6532259571620584091c99570e32390f6ab83194c8f455bf8ca6467aadec289016156e620594a6ab6f194c85355b58a464d62ad9c40b1be556c620595ab89b60faaad4c35303c5569e26c923aab4b194c7d655a38ca64092acec6531c75566626e84bcab2f194c81955958ca6421aac6c65b2aff194c86a55718ca63932ab3c5252a2554be26d8450aa5b136426d8ffeaa3f27a421c44b98b1212e2a8ac6531ee9542e2af850aa9bb1904ace54b38c4a18bc29f52e386c64b8c31c853ea92b11bc1f154938bee50c2a48c5092939522631885d928c152161d18698a8ff19041a3827d074a0792a3ec33d28f70e040f153c3808e4f0c026547386221cbaa37c30f0aca4a0aa33c3352481516e1bd9306a85f0e04546942ea8a70b440d3542f87ae0e0404f8046a857157c289541585be069a9f9c38106f6078a9eec233034d2a9e3208aa6a7af0e9403953bd8132012a9c7c6531e5d4e063298f90a6d70ccc0ec53498a464cf6205933ba66a4ce621f83e8a66b10ec998c575097d0ff61fe842ca6573e045cdc4d91ef92a3602684ad008d2a161ce836288c3115c23049b5950a2e6c4da811115192e6e08995e8950b28145cd810f15094be63a4837f0ef54b2621e958b29254afe31286270a254af631886350a254ace3c38752a5371904348866b0ea52a0e5c78a83018a2562939c6a704561a52791cf231516030c4b14f5386120412791c0c9018e24a26afc4c91abe133278cc3ab02d137de0bb80b69b17095404f4ac5958a3c8c1428f6c9abf174c2894c5f8352308e15d81a6984306a40d34c1f8a660f8a609c6531ed5303e08f85b697fb08cca5f4b7f8f261a4257fcaff1f0619447bf4aff8cae194c7cd4acf843208441b14acd999e195c6624acb88160faa562c28705163c62560c31b27452ac60c083eb0cd21b22555c1e729752aa6199826a954f1e1c3884aa58a4612fa551c52300163cc2550cf1d0ca63c8254ecf811537194c7cc4a9985be09e254bc4bb07fe0faa547c35327452a062b580b694f7174c2ec843a85870a1c1614a6d81ce02ea533c5650175299624084570871298e073801e94a314d42644a3f86a64d7a51ac5a928d6525421e4a338b1210ba518c28725f914461a8827a8a1f1444317850e945f1df439f4a298fce07da513c3332481287e0bb80bf1965280628a82bb0e321c4a4fdc2bb0f5d27a621f83ec8e6f1cdc36549d5843a1a62230c46107c5272e2da8080938b0cdc13549b9926a22e24bec6270b6924d632d892b8caa3dfa477c1fd0452078245ccf51115b194c7a9481d82e62072450c17127b9217e3ca885e8a8f05c42a3487982e24be243bc1732a5d21c62e78d5e8f8b05c43e2424d8f320932436c5e510ed219e0b88df690931244acb4843aace32a2413c64d29651b862ad86e090231e6499a47a986f21ea21dac4a107690e4e35693f2859f0e4c16747f788b655c209ac5cf02691fce17d947e8db31e5c43c444d891e1132164c6d90591051e18a8146810f157404347ef8c964cc23dec20529b91ede184947a8f6717d4a4247af8d6249ca3b3c6b129211d9611986988ec7174442441318c9204c23afc3a72b311d1e2b495948e3b1924a8a46f1875e55fa361c3af2a151a7e2b694808cf30c5ca37465f8ac6522230fc64728cd170e18b94728b7715bca1745b98c9e0fd22bdc5750a2a13322a0c6af2829114620983ea884b129c04e43db8ca63d221dac6310c6a128c1fa83f30c9614321d8c5bb0c4a16e21cdc6b505c209e21bbc3d507ae48da197c5590cc61c7a164c3830622094e3bd862f0e5d08ee2eb877a8393094411e41478ad21cba0a0c37f0e8e1dea098c217031d023612286a08113094c1d2819f0479021e181871e810305d4aef8081010e044408981310fba072404686090c1a178c4df808913960db43b4887110a605e40ba88950d12576c4e3408982ea577c09887dd0102021c0898111039202342c2860d0c1202240bb8909060605e444a879902d605043a093bd0c8626f433c8a73009e00ec22781e31046325c197814682830f64319814083930f6431987312b560506610877a811b05d4aef81310fba02240408087022205dc08989090aba05e444a879902d605041d8838b136608ec04689cb0ed221cc420849f0d16271a046c0890f32577c04080870222044c0ba8177121215740a083b10262)) (q (ReplayFast.packedGroup 6 0x14726533da2a206ac29180052b8a4cf473255c58356571426d94feab8b454400480050356148cb76933b08165714af78e22addb06ac291933d1c2945460d586530356196cb6e91531b96354c8a855efac2657bcabc56cf800a3a02b5bc0051c05596610195450f79594eb298efaa9f31a646e3d4f90d2508a611483628dab19547424231a24e194489241ab8356371c36a965906360ccc11894972e7908c690491750a4a0b14b5d82311efd1b560d586d52caf47dc32891fa9b8f06ac6e396dd0caa45126e3d6dd241106ae0d596b71b8e595cb2c95a706360cccb76917b2d9e45dab76c31b2cbe1ac411987870d26077c3398754acbf354c90756579b8e06acb5b86d50216030413284b523fa1ac4b2b917106664934136857505761e1c3ad87530e2e1c441bf856306b214fc11c85fd0d31595e36a81ab2d6e47f48fb8dc72cae00148fc96c91d01595e3588787292e0c6c92685752c4b1db43a94dc78daa5894b2f85892b4e55d46e396570caa43448a1972b1f95595e88092072e563ff26e3c1ab2cae1b54b2f96590636371cb67c6b10f0e540ab2bd6b72e4619548a341ab8356595cb67965906665c5ab67c1ab0daa5c4ab2bc1ab0daa5c4cb8d9658835706acb12c6d52c4a596419996892241589689e969522e106ae36a973103565b3cb1290fd0c9a4a9a0d5c6d50356595cb12c9b92c4a59662c4965926b106ae36a91f71b7e370c0d59140ad9f26e4b1286d52dda5b3ab9cc237288e3b4ab91d72322815cc6b9886d509b25ce491d9656ae7348ec8fb5731a2863e04b129692a48b5b7480b9245231d1b5636a97392d6e5b749089741220a5cc48bc83332c264964b37952cae835ce4b6e86d52e6245e4199826b050a4004b379612ae631b54b9c96dd2e62584cb7490012e3659bab9fc65122095cf63289178ae731b54b98800915fd57be267813f2cde09fc13395eeae6f104cb5fc1bb00394cae8c69615248b0cccb374f999aa63e6236ac6d52e7212d4b5f83332c26136c26c932b2cde4912995d32b1e855afeb9b86d52e723d5c86f96b722f659fe3589444a48b354c7ff46d5ae6e5ce4b9e966d096a0f94b0984db0daa0ccc135827f248a5adcb378fff200659fcb5f52459aa63e0236acf5722ee3f5cb5b86a9269a59bc8bd831b0f0e1d6c3aa85750daa491425f573da2ea289cb9dcd53240d5ce60049730ae6f5cc4b9b97392d6e584cb74823303ca0c6cb378fc12a5a49648015739801212d47a19613265753d49955737ae625cd611981e503c20c6c0f3826d18be05fab98d7312cd359a4b99d1410ca24512b98d6692dba5cbaaf7d5ef01755cbe32a9208ae5b1364a84572b840a4942b91d6df241559be267813f2cdd59a6b9186452cd15ca62ba924cae4f000474257258caa3d72b91d34d2cd3372cb34572188f24f9ab8fc6572219394632b8e50ae3b09acb8dc31b292d574618d95d103055c061608523097e5c04b49571984fe29b2b37d24d2cde09aab8bc0091ead5c560028e88ae2700247bd56f1800a383a6e5c4d92c25371ead380c122865bc46e38dcb03570b04b4992fd26b20c6c195831f0502147c0d596b1843a07920d5d23b033a06ac51984412d61280626c82870d9212ec5008268ae23121421e570f800a391ab86c0051d0d5c2e24b92f6ae131db4343570784fe060a561cc1114a604345614f118ca63c42b82c6570ca6463ab81c65122e95afe35596bea1cb195c872570182260342b7fc65123515bf6328920cadf7157c38956f98322064c0e19504adef21ac3b552d1a5a249a2b7ad0012de719447fe56f1a2ee41acb4a9142ad4f09acb53873caddf0b1429296baaddb162c2c491fcadd7162c8fe56e989b6584ab73c2090686078ab72c21724a15b8e12f809ead7f1db4b5f56e18aea491aab6d56d16615b7e19b9692ad7f1bac3738a7b2d7d5b7629282c5097e03440899404adb7082c2318682adb30cd4a0256d7887a15d4aba56d58eda1baab69c5b301015b4632a90e2ad9f596425f56cd8caa401ab65d42f056d5b2626c8450ad8f111421756c5905a14c2b61c19b04d95b0619a924e93970f4431983d906ba272ab5fc5690a155af619b9404ad7704fc06856b98df21cfab5bc58b2d5d5ad607b96b3a616220ab58c4d509a2203ab57c33724995ab61019250ad57080c0c956a98b1a10bab53c75d2d4d439e199833721cd5a9e13f86eaad4b11cc21f8438ad4744043269206ad430a24881569f83ce5132b4ec81f0f815a6e18d826cad3319548c356978caa3ff2b4ac3332d270b0413656918caa46ca40bc71f102e105ab47c33303b55a363289202a92b11a4a4a568b8516138492156898caa45d27edc4e11fb55a1e270968581d202c2b41c41329915a063228f98acff19147ff567d8c8a45dab3dc645240d59e632a91feacef16bcaec5675a1a259ce32a9100ace316bc21d566f84fe12dc05f80e7019920762e7881cacdb13641438ab0acd71914a965669a286599e32a9206accb19148d556638c8a42cab30c6552351597e89e965d8caa47dab2dc6512359596608d80c904d9595e32a913cacab0e9411e56538caa3b4ab28c0b1018e12eab27c33722f5593627083ecac97194c8d95649851209aab23c6532215591640f883cac8711e421856418ca6423ab1fc653207558f63299042a173194c85c55cf8c8e) (q (ReplayFast.packedGroup 6 0x97c0504611830a061c37544258abe176c1f143ff87061dea1e2c5ef0f2a093c95c43c18e261e4a1dec50b27ea14321dbc341291d095612a90ad2dd647d212ac1f5240a163485741f58b12161c85b41bf8852170406ec8391066164a013c001077a07d40b7817302da003c1ff8027112a26ec0158ced135e271c33380dd137e1094a79825b136626c40df87df10a21e720dfc3c5078206f40df822103de321206ec66702da05bc310861d078a0f0412a89cd0f3a0ea4184885710b220643f28417037a0fec0ca89c301ba1c3417642558cce18841e283c1076e1844350884f10b24ad43f292690cb206f2013c3bd02de05cc013825482c31a8443f8782804f0ef40108027077a03541d38169295e18140b781731156229c1fd8dbe804f0ef401383bd02de05cc0b08255804200a44514161a95e0ef406a83a702d2181431483ff03ea05bc0b98161112e277c4ed809d07f60954661890f13a105861de80d5074e05840b486270f6e52bc30285fb06120ffc0b7816b02e6199c33487e319da22ac45388b107f600146cf8679024a35341528827036234ca3f1c021115d0ffe1de891b07fe0e9c06a860502d10ffe1de816f02e605b444a89bb005626bc1ff8669139215c4a1a43ff82de05b41de8173112a00ac4d7809713765d8c0fa81d1001e5db40b7816d135e188430e83c5078206f43f1881907fe105abb1c3bd02de05cc0b69762aedb0654b2a81971365246e1de816f02e605b448d976380422254a5788aa92370ef40fa81d102de05cc0b680050052008444a88a3114e011c1d383fb0392330c44d890f844200146a643bd82e205bc0b6890900020e9c00181f5295e247c36181690c521814bb18173110a025c48d81d12eda0ef4487576d82e205bc0b98885000a009448b83fb198608846a6576382de05c40b9888519da0274ad4c2550d2d4c6e324818e9b3f001498d4d43800233b267ac4b70b212a161f38d9e9247193c0c743bd800a08f20fad5a919ea350c0fa93a303ca078c1d3817102de05cc442806907791fa6001816883eb33d40b8816f02e62214ad483a71a8607d41058001077b000c9b9862902d107d66a195a9074e33d41e283c1077a05c40b7816b001e0784bb6976f00d22434bb196e7150a0d8c488830b060e248c485817d03ea1fa43ef81bf0cd2009448b5763874e5d8abb7ccf502e205bc0b98884aedb05c40b7817304aa2212bb1c00302c156a667a816d02e205bc484547d8b12045a851c3e7214533d66a18cf528fa03e41d3800102c205a42fd800506120b9c6d3c351024933d6184816b28fa0e9c3db80d50c4e05a40b2800905ce0bb41a8943b25aa01cc0f14ced89665d8a671cce31b3e33b42708de499c733d467184dd1b4d33d626c84db19e951f60b7817302da51f26bbc6531aed350e0028d430cb635a2a6ec26f0249429618490a4a8fb008444a4a85860a2a129ebc4dd24854cce18295a927ae49da8f3c76d2b121d542fc85d30b65477ea3e94dca3af0b5414b8278a22f133c05d50ab8d5e09ea852c56526653c8e35d93c9057609e413f968495073c8c5414f398ba617e41f142359e723e1c2c68f96845308d411450a3a14642942c4858b23bd42968f3858d23ad428e85590a50b0e428a884d1170b1a162c884422f868e08bc0f2576b8d76132a964ca7b2591567e2ea84330b6d507ea41853d05c20e6c0018d9701c94536bb583b0a26f1ad416f8716a2674c1cacf935e92fb174c4be850c9f934534899913709ba3f228a6d14d283e3f328a6c4e109b64532bb5c5b50baa10e2bb4c11f074e09f2bb2c3672ec95d9e35d8278aecb0be440247f58fea220abb1c26301395d860fd822703c15d7e35782a304f2209c13d575d8d5a1324325973caeb71ab426543a5874a095c1b157598ada1c9ababc049094e019ca3057558d0619fc1c285db0ef55d4e3b3948b0f5d4b262af92c8aea306d40c0574f8ba6157c2fa83e2ae9b0cdcb53573dae7a0fdaba5c4af0cfd5d261d0835aae8f161c39d57458ca64492ba1c35b07420482ba0d4b908b24d0c21e573d87f252e42655129866e44a2b9dd1250ca64482a69c3f707ea157ca69573188ba0fd27edc4d91fb55c8e2c5924cae2f0a9405e571383de4f42b80c33504d55bb61589320a2a3195432d9150ad4701c409351518cb2372c8a8817b2d46481c9a69208adbb19348c655ef858257ba8a8c1950cb64542996c5f12659217e2f5885e8f531e5c3d4566f8d662a620a9c17302a533660bb80b919b12a0654080bca2a345448a055efa5fa08840ce817d27a145468a88dcb2d46440c9a68659220955e609e811ea2a34544292920914625cea8a8c1ab22a14cf618782b4a677196477f532b8aea049a15fc2bd057e2022922c0cf2e3209a28a8d613099e136c16092fd2d2612fc067827f063615d407380d1017604f40938fb6835706ac32991511f3206acada924500123e22922c1ab2b6a45247cc8523027e53fc26784db09b20334803921901ce0ac405d51519f3206acada97012c5545260d5865322923e640d585232b6a442c0048f892d7653fc26d90072cde0ccc133957922fd45260d5865b1f3256d48a44f998356194c8a8800503565b747cc852329fe4cec26c840b1d2e53d474c4f99a2a24cf40d5800929fe136426d96dd03a23e649228d5326553e667cc8f9aab8b) (ReplayFast.packedGroup 6 0x3774675964d1b3901660bc817513fe320c44d803d116a0164463489b82f205d444d80591129320e0ba803b00aa00e44d849ff91a600e44ff48d382f2234c01e88a691cb1ad447246e98dd2320c9539257181d320e32092b898e718b40ba86331331239635986b12a3d1ba647280090dd12a466398bd5018a2a42639c0c701862aba634cd8d19d60a246ee49998b620482374c8e500161ba4ab08d048dd33214374928711ca002c63486390c5a151431e848b000a31cc4cc86571905266694389990cae33e24ccccdb01d226649e48ccf19920aec9f485411999336e29185291bd531ce63b8cc51b9a33a46dd80e90a4a2662634c63911ca1ba4005862d0a8a321494381e70c66526c63485130c9e31cc6b592792dd6516a639c6e90c722394005862d0a8a51742ba8cdb18e614a46ef9643199d31ce472800b18e5336e472800b18e6321437492870c722394005862d0a8a526c26780050cae320c7918cf8996b31ec0748cea98d3239464295690546068cbb34be999b623cc6cd46e991ca002c0f386e9043a31a45f44c738cae3412634c1e70cae075c6bf4be983ae35aa374c8e5000a4b8c31c863d084618b42a283d107be0bac3748cb518c632fc6678ccb058a14a42068bd48dd32fa423c8c7b0dd2376a5f4c62d0c7a122c31c854518d20f441ef82eb0dd2364c6808be91be131a61e883df05d631cc6348be9190554e63298ccaa5c737343288dc09b4b10a425f4d038ca6340a374c6390c5a18f4206848b08461ba266dc8f31b4a103463a4c6b99b6352a472c8e5000e5d8cb698c0f25c654e463552e387be0f441738d4f07b20f84a8d92e30f5e556ab69d7631a8a079c0ba976f2da6516abb1c65b19fe5d8ca2d976d2edf1ae495c576d9a2635acb4a8d86aec7196c6b581e72dd705d4b69c11f2aa30c6c0ec55398d6e4ae2472c8e5287354e46aa48e5a87218b431e848b07a20724472954f198923960f388e508f24f446a748e591ca10b44ff843f2a8600e46f749ff82ea27fc02989be91cb05e447282211ab6353aaa3c6b72889516e31683d90c660f44a2d551f8c5a0f6431983d106b616c40404c6b8c5a0f6431983d118d5546e0ba83d907a25144a50545b86be16dc04053f58d72511295cd4451909303e316817507b218cc1e8835b181e02028a6c62d0c6616cc1aa85b09a9333342708cb2990b32141f083d92a86086a66dc65b1b35336631681750c66048408f83570b61321620d81e7087e0f641f0821b08da367495c8d6698d70d64b694a1f87be0f641f083d11909106e50f81e7087e106c019c17902ee0fa420293b50065106e20d82051986001450fc41b28b608140f3843f19b610cca8d867b143e042c6358cd91a920024321914d19324eb465f514d8c5a49e435d914c9a93287c085862d1a9234b493c930f2299352650f81e729b2352432186bb1b253526085862d0c6616d493c93db1a9133660f3841b040a516c66d84332a3619ec21f8a1f18d6042c3168c7324f24534636c6bb0cf6190a635cc6b27ea31b2635c43f18d633649d98ca9275a332a66cc00903060fb49ed8285099e3362635c3df07b20f841e88c93275a555465c4a1f83ce0f7c0bc817507b20f841e88c6b143e324c683811f03ba01dc9d68cb8943f31acaa381e702f205d49cd811f03ba01dc50f83df07b20f841e88ca5275a554250fc1772dae547c267818304fe02fc50f93ad191131ae0ba817718d64e6c08f94a518fe0c6c63996d72a3e3194af6c4cf277202faa8dc20b08354fd60c1827f050a4fd2a70c27f1bed516e20d83e507a718f431983d2a7eb37dc632531f8c5a0f641e8835d282a1e4a959c6b12565336e20d808103ba19ec33a8cda9bdf32a43298c9e99b702040ba812119b6190c6f7874d0d2537be31683d10f261a4a66dc3d907a24a9c92b835c991b18e431981770d5e09cc35d95ec990b33249d68ca491c3325c64c8c8d191e0ccc926479f856237da20dc43f08360fa2374c17902ea238220dc41b11e5184608f85b488370f9464283d907c219f410d843f0f3e4ffc31c83df02f205dc20d8033030a1844a7086e8883718e431e841a8f3f321421f879f19b60fb42708dc929e237ba66dc00507be0f641f083d119b51e7e1f083d904364c7c1f083d904364a1c1f2863902f218f40bb8df70f3e106c0194cdb99b6196c6744d3386b24a1cbb592590a25320626d83ec94fb18e431981771bee02e4158850891e7546c640840b1b81238653e88f311c2016445d48f382f205d44794c859a6610fc2318c849a670f9431e8633084e11c4105867b1a654ae621781d91b3f15d418d80809a67190c2138d330c5a05d41ec863307a2367c95c86b706b6303a95cc62d02ea18cc2d985b10ea2047a6cfc17507b20f44040812106b134ce316817507b218cc1e886b90d7616c4040812106bd330e693865b1a6932160f38d71190a00140008d5527a2331a642cc7b299a36da54cc0fd09fe02e24edc4fd0a060f8a400c8010e3d27461d1835e9393070c14a89c90321273631884229393190413c49c7888a0fb24ddc851020926ce2b580e4935f0b7ca2d966e92371aec6af8513123617d4bb5491b8016069c16f8544921f1cb4a4388af8ad2132243fc1a710b300140e748518aca15ac26448338d6a1c4489b87e58ac651ca3f1c6b515311f7e992841a8c3b))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4217811908e600f403b81dd2bc123c6aaa8cfc883b10744788d2c936305e40ba81db043a10c42398076916b05e40ba8a75136200e445a48f1883a017c4e58d9b03b2195c0f78dad1a5234c220ec1d1197a23c43748d27148a331c31c863d000236dc20e8d2118f529160e88d0d28b523e60bc88f916c600dc5224d2791e207443748cbd139618b431e805103b6087424588e29a1305dc4868039129923c64e581db197a272c02f8d09044223c46934be99b765bac68948f1939632f463786390c7a001420e8be911e1349e6a781d903de349c32b8d611a53192492b4d099a1232f44e58cc518de318c002954e98c7331431c863d083a318c690c40b11e134264e58d0782f205d4aa981da998732249438c90997b272c0bc8def009e31be0f381d89397017c18d81eb26be09fc9838175023e272caa19287034a330c65e800505be31bc683953298df31bc0c081bb1af132f60ba831b023e18b431980810b6e10e467f81750636017c0f5811f13960694684928719864d7c319862d010216dcaa1827f0aea11cc2448d211a16325c65e813f057a060c01b805c9a43341c6479713196d341e19c961f196133ee6878db10672359a661cd291a820ce468341a580be4a1c0f5935f04fe078c0f381a51985337e0c18d309987060c66141a5834a07aa4e5c31b00be07ac9af8a3907a2272c0c4c1a52266078c1ef83d924ae062432282b8834b07940d29306939705e4024831b00be07ac9838175023e272c68482df2a660c6c0f5930705be02049af827f0aea33fc66f833919f632c409482bd0012334266fc3df07b20f841e88cdf192e28e431c862d0a8a526c26792429a13351468483391ac5272eaa1831b010205d408f862d0c6616dc4e5865b1ba5272e18d80810aea33fc1ef83d907c20f4421c84892a7a0ce466f8c97197a184609482bd827e045a0f5c0810c5a05d4319861080bf05d402f954d00be34840f596eb1b1a0af44e54d55ad2635524e5ccff1b1a50141358ddf1aa631a20f5c1eb00be272ca8f85751b324df4a4f957519c1527e66c817729fa584a9bed37d272705dcaf684bca6fb55d467f84bf0a4633a26ccccff1b1e50141358deb04fe36046fb8cee9b030a241428de729ea34f2690cd21084e3604aa1826d193136060f5954319fe0f7c1ec863307c20f4464c82c5195e354c3bd8cad2eea49046494d2180be272c686c44519ef5dbc21749cb80be33fc6c189cb1a965d8c18d969298eb11cc21849cb801233044e58d9d00be366c23c951f172f15d421849cb887615d402f85ab19fe36843b0caa51b35017e1e883d906ba07ac3168633010216dc0f2821d087211cc67f805f1a1a4e349c9405f87a20f641ae81eb0c5a18cc04085b70872017c3b0954319611d8604085752aaa550c67f8c8f2d5e321a02fc3d107b20d743168633010216dc0f2821d08e61d84aaa8cb700be01eca9f476199fe0874239938d0ec20cdcaaa8cd08ec333fcb499555046632ea0f5c63907be0f6431983e107a20d6c4e58d990ec20adc289955718ea4df40f58d811a16337c6be8337293d07ae0bb977d03d6348467b8129145624540548a0483d75df40f58b9719a507ae0f58cfb293f04a42708a2aa6fb36a46b38d0f19ca0a24bbe8129140931d663a8d2daa86326a63ad557139618e431987610a260f641ef82b71b320f441ad8d2d2a8631d46564d2d82f2334c6448cfb19ba56140274c75996234b464b476187b20f441ad8175023e1d82635cc75000a31aa3b0c7611b31351e13f8aa88ec333fc1ec83d106b602042ba83df07c2351cbbe82bda9c209aa0f5ccff01025a4c2ba873d11be49343cb876103d61cfc67f816b03b64b3c1cc82bd26f936661ec83d106b602042ba8cff1b323594bb18d0d067249349c9d49f197d34b619a8b9789c20a245cb49cb93960f641e8835b02ea047c0bc8d2d2726012464b5393a726323cbb68d0eaeff012464d539382f24e4c0248cb0a72705e446f81e7009e37ba696c3d907a20d6c0408575272636646b28d0d0672491c67088df0f3e07bc6965393810215d467f83df07b20f841e893931a8f36046858337249a5a4c65e80091a8d56160f388dea727191401a83d907c24e4cac2821aa7275df4040857502f21a1c3ae873d2efe07bc9c9577fab0a3502bbec333066a34929f5c4cf27d55dee0f781d6aedb5db4aa1577988e610b2bbbc6af0c855dd60bc863d0c66496c23894e2aee705dca7e5771807627c2bb7c5752a3d5db620d9544aec705d408f56eb8b56547ab69c405267d340ea08812099ff28e41ef83d907c20f446818cfeaac31ac43894cfd9472343c660924d19f9356eab080091ab55576004955cad371ae41a9827caad30d4c9835561801255aa591c47328bd27f60f781d891fb344c6748129193d23564f8803911a922ae45588d7007a23f2471c17902ea0164471951b164600dc4fe551b80a6015c559547593ca243405489f09a034d6c374954496ab0f641e885a92a36020251cc00b1a0255aa478c17928ea28e4478803716a9556e374804eaa37546c1ac551f82ea0482a48c17709ee02e29f4c45b26f54f26659828519714ae61438c82918f4a9c4634ddb897e15d4b4d80809a0b195c6f54d018016356a642c5750241320e0d7818093ff18e431994909397555c463c62d139502c600b80b09137) (ReplayFast.packedGroup 6 0x12fc68e432380be00cca3583232a023322191c03319fe0c8c291950119890c8e99a80328313017c019967119fe10ec21c8d5b0aea16a42398189199232dc7cc8cbf24ee3314119954e831333fc1ef83d907c20f4406e8d1d154a344a08ac05f006659c467f976d191e045421d84391ab615d423980dd190d0456522967114720f7c1ec83e107a210ec2ba85a9022a23846529575198504566478c9719fe04fc62c842714720f7c1ec83e107a215d42d4811511c20af49268ca50d720c6c191948f04fa09fc15d818103065aec06582ff03a6146428f92bb00b620741f64115991e325c67f813f147215d4470924d0d720c6ca47827d04fe0aec0c081830196074c008805a81bb49349c6831b2d6100ce01980dd0312017c2c2811501ba0f7c0bc817507b20f841e886e9009e322420e8ca52a6a340a20ec05f02ea514208ac05f0b0a1ba402f81750229037602f8175108610740198d17088a15e406e484381ba15e437480dd0066017c0ba84451a2e04560c3945113fd0376019805f0e6233fc31c816b0c66045422284470892317468b8ceb0b0a1ba40a981870a263774a1684e11bb212ecaba85ed0a3203722c2c175083b514466c41159ab604520a9c41d116904660bb811912310456019805f022a1614669815319d61ba44218cdc8b0b017c01981152c9a161437481871afa226c421c42d085e11cc2ba88e301021e7e10e831b03b5161602f803302a606e668f94f11a25054e0ba956e822b05d465b8cb32ade1ba408a411982f205dc4a6803711150456b268187199900ce02f811902a6356c0dc8115088a00cc2c28cb32c9a4964666458599fe04fc20e82051169045667f8ceb198e04a4021c13f022a367c15e4033806632cc1f681291a92010c0f38186806733fc0ba813f083a26f49d6812918ca00cc66b41b9823206e422285788373017c08c81530372356c67f86390c6605dc6ee8cc7027e107445a82051a72060c13f8287017e363451f85088af35dcc1f6441d82f205d420e89bd006e22f220ec17902ea00f401d8894837306e40c3879f03ce1aac67f810b02ee34e40c1827f017e13e46ec91e722920d4c6c641b9806a11140c381e70c8a1e7c9258d5b19fe042c31686330b66020418d8353037245242c4924d197d06e669e8a1f006631fa0a9c05f0dd2061c37481190c7218cc0a98513037218e4319851302f233ac6ee889b02521384bb888a88373042c1ec83d1088a5b1c2ba858901020d64bb58cef2c9a379a0a9d49d0232017c31c8633099e142435b815307da11146b88ddd03de289c9ab8d8c82a70fb4222812ba88a34e208cccff00be28e431c862d07be05e41ec83e107a2046409586e9110e013c65081531926061c65681b92482321c64c924d249e15d42c48c952b42328c2a2945c8373042c65083d907a226c42ba85890102328c1ac976b099e210c1f541878c8a5c220a9c179009e042c02f863907b218cc1e88153190e26c42ba85890102328c1ac976b250e1924b84851282a7042c67f863907b218cc1e8924d0aea16240408d33194504ae08c8cff00be05e46ad812b24b63284643924d0b12551c651412b80be356c08c8cff07be05e40ba83d907c20f440bb976d18b232846438c93027e493408a85750b0a16242bc808119460d4c64c9241195a4d9464482b3195204ac14295df03765d440dc8929116e4aec0a983ea823304640c395432a39061eb8d888682330c6c040805f0c5a18cc08585b307be05e41ec83e107a2074419986e9009e32649af827f023200146309547192606040dd8ca882330c6c9af827f0d6e325408c9445192104660c081b11951017e4e5841d0232061c02f892d110e5db455c4c63998e16346684ab999fe05e40ba8cb1194216349268c87272a0ece23983b2925b24b40c3805f19fe10ec2ba89cb249a2916a808c86925b5db408c405f830e107402f892d294a550c64b492d830e062408c488782f2556c64b4189aeda323a0c3c62d0c66061c44385b70232017c4968d171a4a111421785870312346a496c187110e017c4e58119125a05d4004862d0c6616dc67f8177148a318c0c496a91bda162455c4c6380be272c08c8187110e24b40049438957312fc55c80c5132529162229438925b18b431985b719fe24b42228d17198e04fc53a81150d761334094803d0a2a33acb5d9287057634e4b838278925b0f7c1ec83e107a224b45228d171a4a34745b1c587085d29165228a7599fe29d46ec891b1bd929d667f924d2e4616246f04a45998e28cc66441538ab6054a496c62d0c6616dc0c4491b8b1a4932443c05f083a061c63994a51ae2046422281890aea10740c3805f294a35c4b63811883134ffcbb54187883a017c67f8175030e5294b758d73024215d45528d6a830f540420e8a451a1618b4319843b0b6a062402f86bb147218e41ef83d9110e08cc32181e10c8a24b448d8d5f030e151415c966e925b0f7c1f09287000a19bc0e7931f0d25221e522862d0c6610ec2da84b52a922fa20d2c92d110e00e4484418980be28e41e8935f034a0622522ccff0232272c02f862d0c6610ec2ba85b5249a33149238cb30cae4a1c6678cb90cb632ec002966f18c609fca934119883a272c02f8d67294a550c64d8119087615d4478d4a511e104666878db10c5a05e40ba86331b3a16dc2c6808119fa)) (q (ReplayFast.packedGroup 6 0x4a6021841d006605e41ec83d126b60b1c6fd8d23195e0c8ca488cf902520d7c6bf808106725b82094c41d006605e49ad82c71a460c8ca48955502510c8e20e82c71b9a348c0218dfb1bd6162c19142c7806605e49ad804319fe2b4432b8dd30cb2353c004889b2922559c6dd4043883a54cc6ad82c7006605e49ad80430cae33fc44d94911b761494bb984ba808733fc25c813f006605e4163935b083a18e451c862d0a8a05d46e68caf008604a4a488cdb118200e422d8ab68973107456642c7883a0b1caa1843f1ab62b3420e84b91bbe4cdc6e644b999fe5754021862d083a18e451c85450cae36dc519842f1b7615d4088945d280a361a163c41d2a6600cc25c9491083a0b1c6ad8657025332bc6678cf90252010a262c27f25550b1e1ef8639083a131401984b909ea1cac51c949119fe05d41e881771b9a226c47e8dc9116a00241768d4f058e26da45ac41d1b9a18e451c862d0a8a297438d8dc089731314267841d19fe22d46e68dbb1a2636dc29284b8916b107467f8cdb09763412262ccff083a18e451c862d0a8a22d426288b7117a348c6ef95b51bd522f632b88b7883a4b8a262c6b7098922d620e8639147218b42a286331559226e68988fd0086331244ac647254d19ee51993d52475107620e92570c8e00ca20ec0330c8e1072219c42f1b6d1076a9d88c6883709bc6fb41eb8066524466c41b9a4ea00ca06ec0330c9e495a02fc289150500ce31980dd02ea06e420d96eb260607ac31c81770066323432186450a1202e2019c0dd03725bac085805f006610fc1f483ed083a136c6f1840917d11076679840919d1106e01980dd083a10cc02f843f02ee19ec20d96d707da53f4670441b883610742ba8cff2abe00cc02f843f2aea33e46a9955907d919ee0ba80dd0372047c18d96eb1b311076a8f81b8883705d40dc811f063604842ba939286b31914bbb41b9806606e402f843f06b20014ab5435998ee53646e041b9837200cc02f843f29e20fa402f8033087e05dc47983ed099e0d646f184db017233ca1acc63901ba00cc02f841b19fe28e431683590a8a1acc26585750b5200046fa8ccb249a0c6c19c81e31af10d6667f949b099253046c986b31bea5af46f841b980be00cc21f81b881bb00cc02f86330c7a5db4238405f806618f4319805f01ba11c202fc35908e6017c2ba843c86b319ec64d805f0aea05d444a8121083a343c02f8575010233fc1ec83d1271a010c10e812919ca4a1ca7b8358912b18cc31e80330cf611c402f85751136577444a489baede017a44accc11a6219ec64d8cff02ee343c021813f0252017467280370ec3060c13f80b68cf719ec6ce805f0aea05d444a87610242343a44ad54500be15d4040831b03ce0764aaa8d668ec3017c2ba8081063633fc0bc8cc1271a04fc10e805d2a8a079c0ec8d6724b634c40bf8c6b035233fc9ed80111a96308c065467b80660f4e21f842c80bf0f4c64d803301ba017c1e9c3d31b4218cc31e8033006a11c433d8761113622540f1831b11e1226e1e98da10c6618f4019803508e25bac2d480810636577467e48959ace18cc31e8033006a11c41e98da12dd633ec6838cfc8ec30f4c6d096eb1a1e00cc0bc817507b20f446c187611ace0d645aa977d010236c467e84332bc64c523b0c3d31b425bac0f1831b1ab633f233dc6330c7a00cc01a847103ce19ec3b08d83112a08146988887261a36a244ad6eb1a1e359c5aa88df1b61221e14381828ec331b401943d38ec233fa191caa519fd04560f793ac81bb55141e986e880bf326c231803382f200ccbbf8115273e00cc1918d830066221c660805f022a59c46878cff19fa0ccc6b3843908e60372191c033110e330402f81152ce2343c19181e7008633f4094831b19ca4a1ca4797071a61221ea808114864700cc02f81152ce2343c67f8323027e54046604843823206242bcc039085700f444441158066045420ecd5b198106260bc81770232243401d8884822b00cc0c48d0f022a017c67f813f06461ba41a9808119fe00cc0c48d0f027e0c8c37481e7022a017c31686330b6628fc13f95431936010c0948ce5250e337a191c03302f2013c0a98c9a8313017c08a81752605045602f81150dd2161401981150dd2356c6608cff0c5a05e40ba863d1a1e04fc0c488bd064602040ee8a7f0916546a191c0331ab633040c48d9d0aea10ac23c8d9a831333fc019805f022a356c6608d0f027e3674aa18c9b0c5a05e40ba8633008600e402d805d043a11cc21488c30b661a5435b866f0c85010e0218cfe822b00ccaa18c9b1b0605e40ba83d907a2054c08a8d6703120c8c687835906664e44a2743238066550c64d818902a604546b3805f0646061c6d443238066360c02f86390c6605dc35f8323016e339428982892ad90c8e35f83df07b20adc4ff85ad2aa202020c4c03302a604546b3805f07be0f640f78d310c92061c0c982b72a8e27fa08ac03300be33fc6ad944d198204fc687403380be33fc1ec83e107a200ccb388115006a0624191841d027e054c10d857910860d640408575057a04a453e8cff19c23e64677484383120c8c1f083d9022a00d467f841d027e054c10d864924f2017a2bcc6492496017a20ec05f006651ac02f80332ce233fc1e883d907be0f8468e843b0aea10742918d12883b0f441ec83df07c2) (q (ReplayFast.packedGroup 6 0x10fc9ad80470dd252940ba8081023e0c6c0f5820319d6550469c405981da017c02c8043096a3362040c0dd0085016620d805f0066016407686471bde10fc021817501020c6c08c9303025204ac0578d8c825728e43168639096a14fc67f852302f205d40bb8ddb28b2543c01b81d8825333fc6b29405254e35fa040c41b19fe017c29193310101017e02182eb00b210fc076805f19fe010c0ba811928a24c0c6ec8d8f1ae6501421681db1bd611ccb14411980b203b46f7843f025215d42178c0f00865d8c094914d0d7635c40ec81ef0255017e0198cff008652940f5805f063604646c6940504d6377c1638c68823333dc02140ed8066116c02c40dd99ee3632057cc85085d016602c80ae819f54042d8405981ba010c0ba80cf190a0162067c04302ea321402194a501da33fc6c78523019d03b632b8177023212fc0768dea823333fc0bb8cdb0a4603b6076827f1b02552a076ccff04d64bf418d94971aad037602194a5006605d4b7594912a3e047c2ba831b01da037408c814b19d609ac634828509ea4d0469c414b8086547c2ba964300b1046602c96431b1903b60ba800919fe010c08f831b2dd652940768d551b1903b6021951f0aea10c40ba817907650376021951f0aea05d408f831b28a200cca4894a5197e3344135873d27921d74a7140af864602bca9c8cc4815f0c8c057811901ba327c64b8c59008600cc67f862d02f205d431e81772dd652442458ca1191211e412a8575024610b418d81db03b2014c44688a7029603b41ba8497262104660578c9f192e31641918043021600cc67f862d02f205d40b5863d02ee0464b7594910dd2122c6508c8908f22acc53b8255117e26fc12483750b8204e4030892f0f9e088c07583c8823302bc06ecca3193e33fc2919331025102be1918043006628e431c862d02f205d41ec83e1015e5bacb3881290a7e15d402c8119043651dc239814d02a6037455b89c30072230206eccff19b6148c06380dc82a705e40ba81770349053601985b9080a05e40bb814b02a60534448415399fe336c29180c901bb03746b98ded259e363a0a6c177123e00e44c8414b99fe0314201411980b233fc0a9818904de031425f86531bc502be0198cff147218e4316817902d618f41f083d10dd2122c0a980af11c605340a58055047a046406181890a8a14fc37788e50372524415988d11132232c24785cf0e0e1c3446e88b30f3215749bf926a85671bbc0c4815319fe0464061817902d60acc45288ed06ea067c383870d118a23fc48082ff048e1e6497642b38dde0f7c0bc816b07b200f444f819f0e0e1c3416f8897116222cc15982ff048e1e64935889d11060dbc9d2418999fe054c08c80c502f222aa08cc17902ee04642158188883701642ba81288647010c0ba81212a0233fc2ba805900be0c6c1918aa51bb226c46b94323aa0215d402f80332922000418d8323194226c464b432380be0c6c374817902ee210c67f8059001232d432d89b11a8909be08c803b1a1102be47c88d3007600e44f7405faec6010a02cc043006605e40ba80af00be361ca528d6b00b24d6c64f811f063612f40ec84cf03de34d422d934080b301646db8cff015e147c28c826f18b6010c085817902ee10cc3748431087e013c2478c9f031221c401c8888815f016413785150086042c019817902ee36ec5f494911b6e33a4217843f00be361ca52949b0dd2133c02780af0af2327a02fc03300b212e420d8ce90a2a107402f8dbb09ba3724325832304de010c316863302ee226c13f80ab050a248469a85b103261614374489b808609ac175c31b2ec5017e6748265006633fc51c83df02ea0f641e8817709920e4c3598dc9056e0bac02f44b980b2106c674826f0a2a00ccade84bd1b920e4c6dd441d883633a41378033099e56f425e8dc909ea36ea20dc03302ee52446dd93df01710c8e021810b02ee2fa425e84cf0172016467f804302162fa42928dcd006633a426e8dc9058f192c9a6426f80b2010c0858cff02ee031c13794a51b0e0b1c5f4826904fe12f426780a9017e33a2163c05919fe09bc02194a51b0e031c6db81eb19d24f146e4926d0066192c1fc93f9099e12f46dd426f806605e4680805919fe0314021810b00660f641f08c9f04de2fa4163821b08b64f7c9a042c78066116c0a9426f99fe016406286e91b6e49b40a942558862328202cc0430216016425f8be8819f12fc6c7405980b2010c0ba84bf28a236ea02cc0330c5a05e431e8255019e36dc6e9848b198a10bc21f826f0dd235ac0278c9f00b208743238d7b0c861aec6c3426f9ba6010c67f94a52ec6361c18d873f2d261df43b28d4e819f09540199491019e33fc67480e9000231da067c0432ec60c6c67f8db70012353c4d880cf058235aca528d8684ab18b431985b10253547c021ccff147218e431683d90c660f4420e8545008604a42db808106ba51741378dcd04aa557c6dd426f883a54c43168633008604a42db841d0c7228e42a283d107b202041ae945d19fe336c18d817502ee29d416389a3159209bc061841b17e10b1e094862d0c66010c2db841d0c7228e42a283d107b202041ae945d063629d4aae8c6284df0f441ec80430c5a18cc09485b701020d7420e86391472151467f83df02ea05dc4d18ac914b6030c5f882ed04de00245de80a51965) (ReplayFast.packedGroup 6 0x27941bf8b29021a0e3409987d7105e153c1e585cb0b8a2cc459a86690c4e15ac2b38947165603141fd85310dde1bcc59d87430f2519a61c2838313ca171459a85bd146a04a2099c54f0f3205bc0a8814f00a2015406080c51192251c04e809f005600d4007802d15a62cac334849107f6105c40986ed24ca20f409985cb0146507459849ef82de21ec44092650fb6210409c8151092a00d402889ee946b0e141bf838316520e344f2810d06ca0f5c2fa85f916662cec379926b10f6220493287db02a2053c02880550182032406288c9164e251c04e8f53006a028c0994a1f829e1f5493287d30f3205bca9b81390146142c50f880d0ab21574595894707de0424596802d0072232250fc491091e2cac1f78b2c93ff1b5c395492d81820e141bf838316520e340a787d524ca1eac3e98635091a18c44f2816f06ca173ca9b8139014600e446484b30962129c59b8b2b165e1e6c424880d166615642ad8b39128e1b5c496853d0a19059e086811114e22cd42fd816686030d943ea9265027200d43d587d3070a0e0c05584cf13b6028c1ea83d7060204240168b2b0aa627fc311879b1a862cda4ffc3850706125c24d8805965a170e3388b36860318d42b8856f0aca028459c8b2b166600ac3cc8ad310920c04597880529e60904590410396520e34086816d07aa0d941eb814f02a2030402881050206170c9b086350a9215bc59c8b3316561e640648b2713fe2324015809d15a600d4180866902721f2c3e787d10f4a0f24424871f04822cbc3798b210d1e2cea4ffc79916520e34086816d06ca014c24e8b211072499409c807d101e0c049698ad293ef125c41c9265027200d401c89ef813a23224edc9d5128e029c59849d5815602944a749cb80a6090c04749bf937e272c52385bf1495272e2e085c714a926fe2e585cf0b8a30ea061c0c305ea03d2403c16d092a01542f88806936f0c5c2b8928293630e840b440298052041a497c0d30d8501662568058925b15c418b872a92031bec3c048ff82e2157442048fd87be174c26084ab087216c247cc3fb018e14c2381c703290d1f0e9aa80a90b921b14afd886e893f127c3e1489985f62262479c0c501e923c634f872d0d52191437548e58d6614e426648e386f60e7c08c48e184d612f4362873c91bb02f405c800b28dd236e0c083eb04fe445a46cd4770c8e56440a593e891a757a4a1f85af06ae5792468c4eb0ade214432083f6883713d420d48cf8e7e076c3be89d4919b130437548cb9cd6102473648c7918a39ac73684091ce52316a6a88c3881a104c8cc48bfa0b241a42098e2c917b3fb47fd8fa91fc606ac7db48b7814e4d1a45ac36b06ea0dc459448b3962a171c58748b18cb6480a455c4a50251229e25b8da3258d229687c90f5222613847e1489f9fb645a426e8fd4913b3f7c8b6489b91360a1414591c2913740541438fe6913302a407b489787921f3c09b488d8bc212dc2a596311075086e33f825d043521c62f1848f037d210e18d8124904f0c6c3ac47c58aa220e2332c3010cca1c7a036c09f0f8a01ac0368a6e8f8b29dc0348b248a4f0914a9143c38a92189c31a81710a2a0f0c05280a7166a2ca45988b2b166e178408885690f36188c41d8b390fa24c2c3d288150606198c09c832f006a209c07a8529082d0f0e2a486350a4e0f0c00787c516ee21c43cd809f014200d497b85ed0bd229e40358b6c8f8b003c2a4863502e217843e289f70c4600d43e880a1254a574c46647c581ce1e6c5a88b7b022215a405f812519a90f0e2a481710f8a178442186230f360f0c5a8888982224d1a421c7d126164a9407b82fb16511f162a4862702e22d3c59a8b5b16ee0bec3cd934701ee042c08687c1261629cc3d3884902ce2db4028806b11b21f0e127808e8a4f15240b887990606210c07b87c30f7e219441d85e116b62ddc331832f0a4e1f12421c7990e3214542a486270c6a003c413803525ee27dc2f685e914f221c45b6806b013d209e0b8800f0142209c42188710b8a178444487991072499444680a51656004c464488d90220304062813702160594539488996be004c46e487196b6004c46c484390862d7424f88ce9087004c24d88da904f2d6400988d68f7b0f5c1ee82b68e0f0c3c08146e989ee118231fc5ad27d90206a0f853d01020474a2e463d8b0e5b1a31cc5fb0c025172319c35104f918b62c28e431c9e0a2470e45858b0a39d41458e1e8b0b0a1c1428e248af31ac4af344fb8992524c26644b988f2531a230c461099100ce019975e88c300ccb9e4229806608a2219c03329a510ae01989da884b00cc21243a580660e9220ec0332591106e019975c87c700cc99943e180663ce21efc0332e9d0f66019974087a300ccb7c43b3806652521b1c03314690c8e019846085d700cc56742b3806613ea137c0332a090966019950684ab00cc3de4249806652e20f5c033104d06e601994b0834b00cca6f4189806609620bcc03329cd01ce019807282ef00cc9e0417580664e220b5c03326f1054e0199342829b00cc96c414b806618fa095c03325f504a601983e2823300cc1b140ed89b20fb206ec4d9097902be01986b3087a562c2668485183d020617092f280bf1e541ca92f480b30114ac940438ca64552019c17502f2010c02c8049087e04842ba842f00b2010c0bc80330092)))) (q (q (ReplayFast.packedGroup 6 0x29c4081807f010a1f62099c6270bbe17ec30386010f6e2cd459d8b33164e1ce43ca838f0a9a4dfc480407f893a189c2ef862502de01540818b2f0fa604ac2fe8b3b16661e542a6880c8063127459489e50c4e177c312816f0f8e1f440b392b502d629c402a8b2f025617f459d8b330f2a1534311402d965227942dd86270bbe003c00989472506042406080a3026e1f1c95a87d302d629c41c6814e80230e141c189e506fe2ca41ea8365006200b44648011025216ec28b81370272028c01c8b2d00fe003c08489db07de1dd495f407f86ca0e0c1c2837f165227940b78031005a232400881290b76145c09c8039165a01fc2ef81331676181c0958a71165e0e340a884950fb21e9c24f89cb166e1a2c590413386ca0e0c1c2837f165227940b78031005a232400881290b76145c09c8039165a01fc2ef87950a4e17ec2fb824914e22cbc5999529026612543e98b39101a152c2a88b310a8f251c36b86788a4f0d941c1838506fe2ca44f28031005a232400881290b76145c09b813900722cb401a85df166a1ce42a385910b26149c2138b33247218043ba87711662048c26e90c88a8f0e141bf838316520e3c41a88810f0501fe01a81290bbe01fc2a38a710bf6181c3008b3516762ccc1c787390a4e20dc41a833b9006220419d890104d1151e09485df071a01545978153025617dc5998b3b166a1e5439c8527106e20c441a87ab101a22040a7851b0f01149e2c88593096e109c91c8b308a2f2ca44f281290b76177c3e392b50fa620c40b3816b14e20e3402a814f165e054c09585f716662cec59a87390f0214942c8416b8bbe17ec3038b3516760e3c33441678f8e20c43e992b50fa22ca44f285bb0bbe05bc2bf8b33049629c42fd86070c0a2cd459d8b2f0f2a0e3c39c8781092a164428b862280230e0c1c2802d119227941bf8b2906ca0f2c31385490ada15842b7816b16722ccc4a3830301060144008932301ee00e43e08b2d010b1e9c24f85c2810701d409b87cb0f7e03cc42680c102d229c203ac10b02cd00461c183850ade251c2b68b3906061e642b08b3313ca05ac2a4862702de0dfc59483d506ca0f5c1e58051002200e40418085165a01d409b92a50216043459a8a7102ca030440885e90bd62cbc59d87432b3d01d63e587cf24ca1efc1e48839109a0e2c2f48a71164201d459740118ade251c0088ad3001e15b459c83030ac22ccc0b5854902761f1c3e587f10f7e03cc0638b2725de073459081950716090c112402d870a0e0c4f2816f06fe2ca41b283d7079600b44a385830c4e15242b6856102d62ce459987990606151c00780a1013e00d409d87cb0f9e1f443df884d14e201a40358b21165e149c2f48b370c46123c51a454786061e649a393230216043401a816714e202840348165005e2c840608ad3071609042a345bb821a044453885fb1669160e1eb8583014200049b44583804a00c409485df07060e14016894713ca0dfc59483d506ca0f5c1e5809f000e0024031804d25ae29c494e8b27021a0e344ed95d68aff177c59486010bea29c44da824b871a0542016c3d507ae00b40838007013d00c61c2838313ca0dfc59483d506ca0f5c31785dd0ee6176c2eb8b2d166a044424987cb0f9a49943df87a7006215fc016824a8aff279459889470afe0134050457f801e00bc4308ad28063279459685bb16522cd40888b3102de013c4648039093200c405f89471d5e3aec6458557107215fc2c18eb726a23ad2018c031049702f40844031801e00c4048824b15a516ee05189db021216ec007802d15a6232401c849904960242249c139026e00e405189db119200b4084416b8ace15bc4ed40eb870a0e0c03e8133165e0dfc594838d13ca04341eb85bd0c26172c2e28b31166a17dc1ef8129166615ac2b3894716560314181814f0fae1efc479800f00262324033809e80fb0e141bf838316520e344f2810d0c5218d403e85cf0b8a2cb459a816b095a12ac2508b2b11922cdc597866300aa0544add87d880fb12341c2837f07062ca44f2810d0f3205bc1ea83650eba0c0403e87d50fa6499440681370ab2153c2ae80a316562ccc4a384a926c224b4596407d891a18c4594838d021a1e640b7815100fa499441c85590a9e2cac599815309622cbc02a88c880fb2ca41c6810d02a2053c2468301099e1e641b28139026e028c08189471142157407588ff00fa219446484b309622cdc59586630d961c82180cb29021a1e640b783651662155441c862324ca1eac09b80a30206276a099c38506fe0e0c594838d13ca04343cc816f06ca0f5c0998b3309260c043e39265256a1f4c0a8805100aa232404f800f100a2cc42aa92671072251c248802d165520161c2837f07062ca41c683df084a2cd42ff8b3b0cd31ce43c1449387060e140998b3313ca172c334855f16610c061c1838502662ccc1bf8b29071a2794086879902de0f541b281370146124c59889db0aaa4d8408180c10602201c464449387060e140998b3306fe2ca41c689e5021a1e641ea83650bb60f7c2af8425166a17fc59d84930aba251c9b080c10a76287a249c38506fe0e0c5948739071a2794086836507ae27bc3c14133870a0dfc1c18b29071a2794086879902de0f541b283d70a9e04cc3e98813101a124c2478804946b19c4596481387ae0d941ea8383070a) (q (ReplayFast.packedGroup 6 0xdfc59483d506ca0044595802d00fe00c459b80830252176c3bb85d70e5e2cd459c8663011a02145974083870a0e0c0508b3b00222cac0188b37093600b44f2837f16520f541b283d70796152407880870ac615c4599894713b60f0c3a187930dfa1c1459380c705ea511407980830f82002442981cb0f3a2b4a043c385070603c4598854901422cec0088b2b00622cdc24d802d00fe27940b783cb1672198c06788410c46203443288570fa220c40438b3302661e4c37786a1077e1c7a099c385070627941bf8b290e621d0c59a811119e9021e1c2838313ca0dfc5948365079615944a389db017e4a9404387431669033e1c2838300222cac0188b371672198c07880a1167600b403f89e506fe2ca41b283d70796033c5998565128e276c05f80870e862cd42f181be810f1e4ca3c90190dde1c24043827710ba3f9c9328337026d033e1c2838316562ce4331862f13ca05bc1b283cb0a2a17842f485ed0ae62cd45978a710e861bc43478b21048a1bdc593870b01aa190c0b484c90cee033a078c3850706028459d8011165600c459b849b005a0f2c212856902ce15ac5998b390e86251c33187930dde4e6443382450bd22c843478b2e81430e141c18031166e00b40088b2b026604a405085691672198c12540a1805a04cc0948549070a0e0c0088b2b00622cdc24d807f13ca0dfc594836507ae0f2c0508b390cc61dc407885eb166615944a389db017e40643bf80870603218c34e40f182de210442b869c814315240b785630ae22ccc4a389db0bd620ec31192f70f7e1f4401a8137021604345388165018203c4007801301422322099c07f070a0e0c0088b2b13ca0dfc594836507ae17742ed85d7165a2cc459a85530265092e1c2838300222cac0188b37093600b42ed842502522ccc2b585eb0de6219c4a34249871e17ac37992f0811b0e141c18011165600c459b849b005a01fc4f2837f16520f541b283d7025217742ed8b2d16620f9c2a9813316761a3c590808d10ae1f3c40c92a50832028c4ed800f021106fe59885491652279459a811116562cdc24d816f128e276c1e192a516661f34932856310a620e459c86a3011a179c93388c900db003c0364167870a0e0c0088b2b00622cdc24d802d13ca0dfc1b283d707961094599856b0786251a042cb310aa6126c0b781110bc6210431188570fa21e7435192a502722b4c46489db006a00ac30e4031805a0e141c1801106fe021459d868b0d12077c018816682d7035c9b04167870a0e0c5988b2f16560dfc59483cb0ee219c43358793165a0fc4321925707ce1c2459983fb233204ae8ea833522c900c61c2838300222cac0428b3b005a1a24597849100622ce42ac807f13ca05bc1e585db084a04a4599856b128e17a43b8866b10761e4c321882f0dde1c2c47c8b26810b0e141c18a35005a04ac0948085070a0e0c0188b3900222cac4f28365087e059c2f985ef0bd629c45978b33084a1594598894713b602fc1f3816b164e1bd47fa866b07e105aea57875f00d6042c464801324cd059e1c2838300222cac24b802d025604a41bf8b29071e00c459c855900fe27940b783650c4620343e892b524d21bcc37a8b33164e10942b2830113b629c409b810b0ebd05461f38ff68267125c0b781110e7221c42f289f7165e188c02887d10f56092c09c8a71007201ac464412b870a0dfc1c18b29071e004459580311672156403f89e502de17742eb8b2d166a125c39c808f8bca4f3a042c3850706004459580311672156401689e502de0dfc59486ef011e04a42ee85db0bae0212047c62f0dde0e141bf838316520e3c0088b2b00622ce42ac802d00fe27940b783cb0ee219c43358643165a1acc24b92f10be617bc2f285eb14e22cbc59a8b330b6214dc2448168806301fc1c2838300222cac4f2816f07aa19ac01887750ce22cec39786790e522cb42a485690ac6251c4ed86430e02125c5998b270bd60bd406387b4810b2cb45988b35092e21b203fc383070a1e6c3ca8799166e2cec59c80318cd60f543ba86430dfa1ca2016c3850706004459589e506fe2ca41b283d70c4a189c2dd802d165a01fc01887951676181c09585f9165e2cd40918429086a346203fc627070a0e0c1ea85530ab22cc459c80558dae1cba018c4970b76177c0b789f70c4601443d5824b14e217ec3038605166a2cec5978739037d00b61c1838506fe2ca44f285bb0c4e177c3128011165605bc1b2802d119200c4538838d00aa220c03f80850c461244597812b0bee2cec3348b34810b0e0c1c2837f165227942dd86270c4a2cac3ca8b3b025617e42ff8b2f02462ccc1fd8d1480ff189c2ef838506fe0e0c59483d50aa615642a68b3116722ccc4ff85f50bfe1bbc59a8b3b0e721e0202ac36507ae1f443d58139049600d4028809c806316ec2ef816f0bf6181c3028601166a2cec5978b330e721e541c7849110921534420833a805b0e0c1c2837f165227942dd85df00222cac0b783d506ca12740168031128e156c02a8a710bf6181c3028601166a2cec5978b330e721e541c783fb1076210440a8881082e19443c040558c4e177c312838d00fe0154597812b0bfa2cec5998795018a1e8a03fc1510fb21f4c3d3880d078e023a018c365070a0e0c4f2837f165216ec0088b2b006204dc05183d5005a12742ef816f0266) (ReplayFast.packedGroup 6 0x15459785ef0bd2178c59d8b33166a1d0c381947916722c9c17b838900fe2cdc255868b165a540459080390b6e090c085929680ff093c331926280ab12842528b2d166e00e49ce936c805b27940418b310b9618a4246863102de015405f807f166e1e6c97b880d0c4600e441287d1165a04dc95284a90216043403a8b35165629c4028816501ae2ab45998427005a0fec23e407f80f2279459885cb091a12bc2558b2b165a013c1f3803925ee0fcc64e405593ca020c59885cb0c6a0154084894700fe1e6c6338b37002612bc595407f8c6a12340b792f70c4600e43e88b2d026e12a403a8b2b00a201fca19405593ca2cc42e5848d02de003c0428b370f3620f431187a70fa2127c02a8136810b01e459889e5095e12ac59583f3165a013c1f380391d6101f603c83cb06ca0f5459489e501062cc42e58635091a05bc05189db020a04240078085166e12bc25284ab16560fcc5978b2d009e0f9c0438039193a01f4311408593b60f5431a80a30212003c08280c107960d9459480831662172c246816f0f36021401c8b2d095212845958b2f010e203441e87d3105a1bb40818a7101ae2ccc1fd841509b614b2043c5e90be22ccc06b8a70810b093c3cd8b310b9618a4246863102de01f404886230f62499409c810b021a044403a8a71166a035c5998aad0bd2120c59740839662172c31a860b0aa615542ab854b16562ce44a38b33095212c43818b2d11922cec1c7808309264db408680a302d629c2041c7c7256a0514934403180220e141c18031166e12bc59580830ab2156c2a38b3881070e141c189e5002200c459b84ab165a173c2528b2f096623242578b2b0c5212340b783650106028c9b687cd0fa21e9c0428623109217bc2f18b3316762cd43a188fc810b0e141c189e5002200c459b84ab165a12cc4648039095e2cac2468799078e2ce404886d7028e00545694083870a0e0c4f2801100622cdc2558b2d0b9e12cc4648039094a2cbc2578b2b0c6a1234318837f16520f541b283cb00fe01f4411808310360f9420a844d07f62cd459984c10779020e1e5836507060e141bf8b2913ca00442468031166e12cc46484ab165a00e42e783d50c6a12bc595807f00fa1294597863102de4af428586d716721e6431188490bc62ccc2608b3480fb1f443dc81390116015602880748063004431a848d070a0e0c4f2816f06fe2ca41ea879b00aa2cd42e28031095a12a425088c916562cbc2f1807d166621242a683fb0fa220ec9528815014601fc20a841707ca198c95e86d7167101fe00780130212251a03ec3850706015459a80110062128459785e309522cac25688c913ca17143cd848d02de01f459c85590cc6498203ec38506fe0e0c59489e500aa2cd403e92a50146004401884a1165e178c25688c90b8a1e6c31a848d0c6205bc1ea83650dae27fc381850d0dde1bfc59d853d071e26ec1e292f101de251a03ec3850706015459a80110062128459785e309522cac4f285c50f3618d4246816f06fe2ca41ea87c724ca4ad441c8559167227fc38186ef025e2cea018c38506fe0e0c59489e500aa2cd408885c5002212341b283cb165a00c42f085e30bce2ccc5978a71094e128c4648b2b0072093c09c944b0f9a01443d392b10122004c4a34031870a0e0c596837f1652279402a8b35022217143cd80110c6a12340b783d506ca00c459c807d14e201fc04288c90072020c09c92cd166502161ea8383070a0dfc59489e50022123431a879b00aa2cd403e8a7100fe04442e2863102de12c42538b2b165e1564214880d1062163c25a86d10a19020e3cd816f007204e4a25926500a220e4ac3855d128d01fe2e2816f01464a9493288390ab215745959327128d01563cd84cf002218d43188385070627941bf8b290eba00c459c80550e621dbc3a18b3b071e020c59685cf00fe2ccc260850d014602142f78b2f094e128c464804f165600e433186cb1e1d02161c2837f07062ca41c7801113ca0d9403e8a71010a1e0437786f50f66038c59340858b9e12340b7887b11024994420936d0ab223242588b2a8107123425684a9094223245958b2f049e198c2f7816080ab0e141c1803116720044314848d0c620f2c02a84ad095212844648b2b165e093c2ac866308aa1a842d8884f096a13044168b3307f617a429586ef0de61e4c59d40558da2015203fc54f0f3600442468385070627940b7837f04922ca202ac38507062794596803116721e6c34d80110c5212340b7837f16520f541b283d7079601543c98b3b071e0934569868313ca173c31a848d0c62192432381cf257a142405184c1016e2ccc015854f0bd6232401c92f680ab2cb42e78b390d3618d4314848d0c621bbcbaa86410c92191c95e85090146130459987130a9e015409b810b00ea5404a1840558f961f343d288530cca21545699237164100c6008863507aa0152016c4a1165d00461c1838513ca0f5400885cb166200b459c856900a900b61c2837f070600b459d89e50022171459a85cb16620f7c2e78b2d0c1216f40758a710bf604a42b3856b128e170c1818b2b16661bcc594838f065e1eb442d402d870a0e0c4f280110b8a2cd42e78b2d0b962cc41f085670ad215ac5958b39128e170c18183cb070a0e0c4f285c5166a17e43a187930dde18543318301065d00461c2838313ca))) (q (ReplayFast.packedGroup 6 0x3d41b480c7170d023e3ca808f048e033c5de8bab12c62e642f285c1092e05c41c78369101d023e3ca8af7161e22cc4a18b1b072a125c0b8808e819f0dbc123817d0d462f345f88971071e17940b880ce8d471e541ca86a3183230144bd85e50b82125c0b8880e8d47099c87490f1270a43b2350c7950d422f545d08c29130a2fec58281710152091c0be828c8d431e542f586a117122e4c571895d072a0da41238171256d1a863518afb15e22c0c3508b068d470dbc123817d0de61a8c5e986ed13051bce5eb89870ddb05c442f46a38bd612dc88a8d3b0df62f1c1c780ce8d371bd44df869b0de6276c45a816f0d46254456d8b73169a005c44446a38f2a17ac35184970dda20ec4a78ad90f7e005c07b46f5968e2cec5bc8b7516d62d4c5b08b7104ce12dc1f3919c8de72cf45ab8b2b16b22d243508b5a8ddb125c3ca83e70b8e1b5c4a48b4502e24b1a36bc5eb0f2a0e5437d8dab25e11a8e5b28b69167e2d2c59686a1896e1bec13391be8d3b125c671884b0b8e591234dc9e713da27ac05f89f9137e27cc4f88395092e338c3ca85eb0df64bc2341c6290c6a14fa229c453025119a635586452da9199e3b38d530c86197c3d746658d565892159c7f70566120ca3b465f8c82197c45794348cc70a741db46618c9e0a8424a82788c471ab43a488cc81670a1405941438aae050a30ec3cd07aa0a5c1ad46198eba1ac43c392b30eaa15d418d936f0979185615d96ba898f102c20184310a2a15d41f584cf098d184e30089b08c1f16acaee460b9aee35a2304c16f02da51f22f8d7570871179e152839a8bc705c40b685230199177e152952484af49c434c82572ca9177615092d48b8b0a841cd45c38f1e0b8ca6845bb8ca6380a2d9c2a50fc5164ea1782b48b230a843f1458f88c61a1a2c1c39d0aff0e9c08f456f91c60eac08f45658ca639ca2adc33503b115560e182d7034d153e74486511d09151e3298e64875b1924a1b8463042e53ec24484210d05067e0cf83ad0a4e08ac08c837d11c606840c54537a08258e48be419f875a149c1158119053609ec1d685270456046414d86410a6e067c13a45378a4e08ac08c829b032114b632990c28a571944905452785a2272228bc6352581142e03d805c883b1ae420e44f185a60a5c13a44e5880612dc21840f385ea031c079410f821e04da266c39f031112be0b887c4895312646b7449f814a0dc43f987c9026d126e2fb84a1025107ee0fd94ef023112561ce819303220c1c0c444938ad25bea246ced308fb194c76b444dac82423221ad5f71f9508f61e583d7047910761a983fb84f60fec13e4419a88e5b6c3469436882f193c0c9818f04fe06a4b4294c9099e5b4a20ac6b3099613242ca853302510f6627b925f0c8210ec1ec83f6881313bc52843ef8c0a4e6a1ecc3ef07b2131a1dad5d9286e17dc23193e90c8e0ed4992856725be04a21fdc30503ca078ca758072878f20bc43e43c581fa02e21e1c3c30812505a1e1d3cb21610efe09089b102490ef605e800504950e36070812684ef078c0f0834d068609da1c2c3d707ba0ad21b5c1b103010cee87f82872401092632085ab04921332197d20b0ca24842181c65b0ca658cc7904301812a012213bc2270231093e2cc93fc849b13e4a16424ba8de02e2124c6410b56107426542458aca02e2112d2811ee506fe2fb8b8107e60fe42518641091613242ca815282d71d9c2b4975282cf517420e976a815f10ec3599463015d0596040927f283d058613d957d00e5051635c930507c61442099c6190c2a54aa097c7c9027504263dd87d3029d04161bf835b0cd6495a081c36b021a0314a9b40f1814e172ca38813681df1e1c34940eb821a04da071c4b1004a027a06bc0df2775033e3ca83670e724ada050d2690fea0892048c5d106f204e2046c01305ea156c07a408789e20fe427880868117195483440878c82132a042c39d0311020e01c80a51bf901fe35684f9099101f61bc8c0680eb17bc248884080ab05bc2e894430ec500c62a983e7258900b613195a88057000c3614011870a0e0c1bf83d506ca2ca44f2816f0022123431a80311662172c041802d119212cc25884a7095a2cdc5958b2f165a1e6c1f380550146276c0828109010e003c015883d15a61bb4333841880ab0e141c18011005a23242588b2b00622cc42568b2d07ce12cc59b879b094e0d941ea837f1652279404185cb0c521234318816f00aa188c41d87d1105204dc95284e502162cd425a84390b6501561c28383002200b446484a7165e12c459584b3166e27940188b310b9618a4246816f06fe2ca41ea8365079617bc2f485e30be22cec5998b3514e21d0c38194790f262ce459386ef05ee198c1c4832f24c621741229265164204dc0348074805b00c40088383070a27941bf8b2907aa0d941e5807d005a183c02a8b2b0952128c2578b2d165e2cdc01c936d0bde17a42f1824f0f9a2cec5998b350f4e1d0c38192e128f22ce40288b2705ee01d41c4929680ab0f2c1b28383070a0dfc5948011006201f44f28b310b96123402a8075026e1f34429807f166e093c33086a080ff0d941c2838313ca00c459885cb06fe004403e83cb1652015403a81370f9a207c2558b2d0072212a02ac3cb06ca0f541c1838506fe2ca4008803100fa00b43078629091a18c44f2816f00a2) (q (ReplayFast.packedGroup 6 0x288c51b80a904ce3f82078c7950bd64bc41c7839514290046671837f06ca00440c680f105de2ec44b48b91174e00f4120969d109506365d58a0d12c62e842e3803d014e212c937813a820b02fc0828139176904160828a1b14a6296448e8a2b021f0bc40da8395018e099c43e87ff059904160828133014a043c185413382de260c4d0898f12f2125c3ca85eb0b9e0e3c978410f814a043c61f81f917bd043e05282fb0b9e00f409d93230f96003c3df81cd0fe603cc4268009018205a454a410596de30e44cd8c2917d630442e7803d05f6029413393231fce104c7f0401787e202fc3ae818d020a005c5b78bb5162a294c4cd817d0265005e1bf8017021e2c3c57b89df15fa2c14055828c802f0d940088bab15d22e3c5068963002e2e82082c0bf06fe0d943ae8105002204e4671836f01e3284c5048a070f2a17ac35180f086df0bbc5d88aed12d22e445d38017807a0bcc00b92ba85df172c3ca85eb0d4649a443d887d24ca1efc17780a7048204ec01e8b8a85df257c4ae803d0d39090605380f2827325845d48a0b171a2eec5cf81710b9e0e54036c7950bd601b2082c0bf020a04e450d8a5913ba247451581b5072a1e540b892b513e2091cbb2413999c6043c4ec89e313ae171c3ca85eb0c2e01b2082c0bf020a04e405588a50b96043c177824105e20bec49e42ef96262c0457c8b09051b099c1f38fe0848305bc3ca85eb0c2e49a443d888324ca4e940f8813a827304e45868b1912822c0c2e7803d0f2a17ac052970a827305bc123817d0266268442f896e826702943638fc4820b05bc05f828d13b60414185810f914a226c0d881bb1f9200143164105929225544a6894f12961e542f5839501e3171c036c49725e1017e12986730ce219e416486ef0ef608ec2de862f0bb6520439780bf031a0f34177805f020a0a34036890d128e25444a7895313b604e2036c17101e22dd44f98b3316de2dcc5a18795072a0dc44ed85570bca49a4978887710f621f4441848f11ae49943df93a5021e2184120806c81e315440788b3b13ca2c9c0da89db026503c605f80f113e227d4a3a8139896e04e2078c55106e2276c09c80f106172d040fc8b7085975acc0da40f181e212dc5a240f18aa2031c07980f10f76042c95a835d036a2de40888b52851b2b4c56e8ad515b6273c49c8ad913aa152c0fcc1b502675acc07941058ce219cc11d877b0b7a18bc2ed805f05de063405f86ef020a04cc57689d315d22b84573946d12761e541ba803d0bd6152c063828c826704cc4f089df13ba242c25b80a902733f0c80782871fc904ce1b7803d026602ac09d87c70f961f3495a87bf103e212c09c893d128625140dac3950f0904e62ab87df160a03cc578413382de2c5c57a8b15163225042f28395018e15443ca80a502664bc2082c6710ce608ec3bd85bd0bb6017c177818d017e091c0da8795020a0dbc0be813902de00f40fc87ed0fce1f3c96e813b072a02ac052896e827305f41b7824707f2229450d891d0dda294a082c6ef020a283c5068a0b1222280c2f2854b096e0e540639269078e14ba082c79505de0f34377816f06ea00f408281390276042c1ae86a305964e940538883176e179493442cb92ca04444ad41058f2a0bbc1e687cd0f9e1fac1e481f70d46074408241b5817e06d45e18bbb1782284c4b48b910a9612dc2f08375007a029c0638cf1051b04cc97b41b5848e05f40da8a6914b2298449384b701523f0a0dac36f007a07e43f687cf027602ac05289a080bf063405f805f188a2c4c5278bb116d6312461f817d0615017e177818d036a10ec02f41b5817e2cb44f68b6516d22b5c4ea8b67167e05bc1b884b710be3f0c0da900c80bf02fc14682cb00be2824524891914320dbc376405f82de0dd41dd8bab17162ea44af805f0a96029c34dc7bf01e50eee1ba816f0f2a05f41dd8be1187231041ca80ab2212225a1ddc16f10be2f8c5ef830b815612dc7e142cb961e2b9457989d906de05bc42f428d817e0eec1238b0f15ca2bcc5888b0d13b224fc06380ab0a9612dc07890050b1a404a129c3d707ba094a0a0c2670595033e32a8ee0811f19ac04787290d9a190a047c66b07aa0bbc18b8311062a0c2c33886730c86063436697590e4e18bc2a485630ad21dec0a083f10e621d0435b86b90e8a1a6c04780cf051a2e745768ba717622f0c5c88bbb17820da41c48247092e17041f385e1096e368c407428d8d420a345ed8be717ea2fbc4ba862117e51a865898b1f16322c2458e89450c43125c1f380a9114d0a36123817d0c420a3460b8c01184a307460584b707ce43d2146c2671a5e43a4878828d09c2029452c46219316265c4bf89a104ce0f9c87440cf82e225d44b4894512fe05f41338d2a811f1a8404780cf0c421b5c37d8d3f1bf11b5e0b8893d12de25cc0be84b71a7518861b785eb0f2a1884123885f0dae2f3c5e48bcb12d6125c1f380a9258d1b5e3ca838f28ae5d92310c7950c2e1e0c4408883274a08fc31086d70b82171c58b46d7962216fc58646218f2a210403a849716161a3456f4617871e0e5457740cf8bd61e5435187831102185c0678aeb15ca170424b88408c2f05c430b862112b2257c4b083e70dad033e12385eb0d461e0c4418795274a0da44ad8017019d1a8e1c78395170d033e2f587950f0621f444187bf274a) (ReplayFast.packedGroup 6 0xb34061808f028e06cc07a82ca828f051c12085e526aa4bac9344147859603c45e08147174d0b2e4d3898b028f12dc1f391e4811f0b340618147011e26ac5e181391869023e120935510d221bc95a87bf24d2023c1654147859a06cc62b40138cde0c5400886790e521cbc0a386ef24ae158c32186b10d661bf43808012859b16fc2e485c7188d0b2e2f589a2848309044b1896512ba12dc5428104848305c4120860d092e49a45d08b89174621f425b80c72b5909063ca828d25e217945de41b3836649a443e87bf048205c4047812f092e2e92120c9a5039626a44c484b7150a0a320d9c5e50bd6314a07acbc5186e31540b886208187030c5d8899701e2312a061c0c3175e310c4ca8be50596023a061c0c3175a264c078c08f10ea4d52061c5e50e6649a443d887d10d61efc3b4935507722eac4af8b8b018e03d2041c16d02e224c2009c2610cea18bc3138013036a003c33783f1137e02fc04180f103120e841c381b30186058e5238a5314b201b451d40c3831a090c2f5828d24d221f43df810f092e286448c80c31379043e48b808f140d03c605f816319c60634121810f01e2282424b8a0682c7053c48e8a4714a6296451d817100d9020e13086750c5e189c00981b501060e1c12c9316829f053c1c4838f17dd053e60b83951795020e13086750c5e189c00981b50046020a082c95f12ba01b44b4408d86e20b3a041c0bf0cea26fc13081b5001e19bc1f88627029e020c085816f137e003c0028003000204140b194e306c226d43ee8ac3011a17ac17d80a52d6a49a20a7c67504c206d40078627029e042c0028003000204147e4816329c60d844da80ab0cb622f20dac1cd039e002412c82390d3210ec28b414f85de053c1b880ab061604dc2f592d0829f09040a781b512bd09060b782f1051a2f0c5e288e90bc21e5c1bc84a88027098433a866f07e216d42d8810b084e540421c868d002604140e6821704b2003c9b98387017603240418ce303f20bbc12982f506160904166430b85920dc405582cf13590bd63ca85eb051a207424b82f1059223da129c253029d0bc624b82cc85df0bbc5df8b8f12c60de417a88b685df0b241b880ab134a0b3e17d934683f306340fc8243941a292452f891f027228f20fcc5eb051a49a443d886b03f2053c9aa8a0883f3125c24c88a2831b293c4938a43142629ac09cc3e70f85020e06480830272291c5298a5903f20a3209cc0c9027231345da899b06f2063209cc08302720dc4046818d85f602949a3408d9342223c4c1849d0519020e0b9816f1151004e0ca80050176073c04f821704b20e1c009817302de338c45440138192042c046811d0486004c0c68083189906360a0818d021e297a0c6c371015604dc07987cd103e06345ff826717b1063624b818c828328445d28241177d004e009814102a20b3424b8241051a284a166cba711ce1264146424187ce125c225828d104625a45c8930b048105465e08b99141a258c5d08735014e05420a0c0831769004e16681411336294c4818013185105069aa88690ffa0b2450e8a2d05e20502164c6c505910b3604186c5021e0b2605586d8810707e4146808318590a362f5812e848703240a7828d180630fc61c88fb17be2ea45c1836d04850a361298a09021e2922129c379036a265c4c8896d12ae222c4af82438486217a0dac379014e1b6409b86c50f962eac34d8b8a829f2ebc4ca8c43149a2f94063849e819303240a785c90b9629320a7c0c9148e174461e40c98b8e17342e78a56811b02343ca80c924d221ec43e888110d61ffc3ed8841036a094c0a78497093223ac16788ba829f053c55e9355150d053e1679455029d094e0fc8ab5059e2f7a0fcc497093223d20dac1b5029e2a0c0e5935506e6263c44784a91239072e4ca8497131106d649b892926aa24c20d9c16d02e2338c49840c98bd617cc4998a8b156e23044e18013155d023606481b30106125c046408394b226844838bbb0027004c04141b3931630c45218ba71522127a046c18d104602349858bf718aa29ac12089ac8193265c6228be717622afc52780c9093d06361f3844a811b208c410930b10e64d544b48a8317220234474413b8cb6473a097c79525e1041613081ca811f155c44c40759c8a43dc0d990ce8063125c2e3803080bf15c418b872c802f227c44e918880230044047866b254d004604786ef0e320b2430d86410d521ad435986ff0dfa1c0433c86710ce6094c02f83cb06ca0f541bf87790e5e189c2a485690ada02fc1f88017020a004403a812f015602a448f412f81e604ec1338bfb025e301209dcbe1025e2f52079cfe51fd213647f0407599c6043c055807501e604be1f38fe11fe63fbc14381931f7d03ce2e5813b16c2262c5ed803d025e03ca09dc5cb0bd6063459e8bc7007a0e3c968813a831b172c0da887b10fa49943df813b048200f44a540758156063403a898103f22f420c6c99717ce302c17d80f3018e0e2413395af0f7501d62e580ab0f2a17ac03a8b3f12da2f2417d838f0dc249a4978810311da21ec2488a9324ca2f74035813b006a33b203ac7950b9602ac0da885f10f621f444092650f7e01d409b8241131a042c4a689770d1a16d411f92a51709043e087818d149e246450c80a903f1043e5218a17144a043c48b418d8b8e125c1f380f1124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc02f406bab060fb202fc3ab295900e67d4808f1f61009e0dd889a8027004c01c83150e52017c13080270e02511498b94ca804f0c5439494d10c82009a02fc261062a1bf4a22931880730c54009864500710156313862f287900e6130802783264c62009c3150cde009c0098549025a5202013c3150f424d3434f401384c219d433783150022004c35f802701221bac33486a90d5e1ab439694870c5e189c02f807d017e032401c8bb9175225845cf8bb514161e5c1bc876b02e2125c43988410bd617a45dd8689176500e633a806d010600e44d0899f130624744cd898f12f21e5439a85eb092e015201cc2610cea032433783f1010a0d9c0448c3d1856314452b8c4d092e1e541c786fb0bd6029497b8bed020600d401c810f158e241434c806b013902261b382fb0ed621a443792b50f7e1fe40448c4f14a630a439a80a520323fdc20980f68113022452c838f0e6a17ac3c1408986ce0bec05287f30db20a442928337202502160648a2b182e300c6088c1517f20dc43ca85eb0ed6125c43584ae8107032413086890d161bc4a748439263216c40bd8123010602146018c11182a2a7c6068b7d018a1e5c996408586ce02143fd87f90f9e21bc3b58ac714ae0294075408586ce0bec149828f014a099c50d406d8cea19bc1f8806d0d121bc4a74843901ca16c409180f50106029450d8a57138228ac9ba8a548107267c498897912de4dd44ce406d8cea01b448e8133133501b633a80c90cde0fc40b88083014a3fd480f90171fd602140368c51182e0cdc36c406d814a05c40368735066e30ac209808c80db300c608806d17f102160a7832d021e305c1cc8b7c810729640b1838f145501f604886690dd61abc18a931929c60d84085817b03120e1c1d083a30d52521c35f808501060224064816300fa26844c1899b00da263a048c6cf0c8502265dc8ba915122e7c5dd85cd0be6125c0974085862a02140c483a30d7e1bbc39694870ad21bac33480c90d5e4c640bd94e306c2042c044809100fa2ed45dd86fb171902464d0899b0df625ba044ca1b14a61bec52c407d85f60dc405280a8804f004c35f82610cea19bc18a8011099e1bac1f886690d521abc356805f0e5a521c3178627004e02fc0648091031213341d183a1010a4c640bd94e306c2042c044816f024216c4a8080c304a6029c03e837101560bec054d2a9026d029e0728a830152029cad28fa88153258c4b486fb12b10226121818d0df60222048c4cf04c202fc06480910152031c0788977132a0b2408581110b6a264a078c0a9099e02fc06480c7021a02ac1b882fb01e204146048135021604442da8c46826b309c9a3841308163ff2086c99101e2310a063c0ab06e201f407880c7183630bc1f384e91fee04d47f040c781560dc40b780c717fe043427390131fca04d641583370fa204da086c4b70a4a30cc24f810b0b69041605584e91fde20ac292930b0fe5031e24b80c680fb02ac0b7807d039626244d280c787ce339c962851d1fdd01f6055816f0f2e0b2403e87a9021621bc2da882909d20f9c2238985111a261a054c16f099e0324054895f12ce25744b1879700fa125c1f3886f10e62104414851d09c502a626780c9017e029c054810d018e041436c8b99021604442da8bbc821b2ec45ca8baf0de21b640868a86820b133c05f80c700fa1b64437810b105216d427484e7136a0f9c25b86f11869031e5e28ba50de253a41f380e515063e9a054c0a702de133c064879501522ebc5d28bbf0bd600c2054c7950efa029c26780bf00fa1b643d4886f10d6042c41485b509d2139c0548151088e17ac25740a9975a12dc5d54091899e03241308243012253a40c687950bd602a45048a11140e2444502849706da5bdc25740a98f2a031c0b880a901e229340188a4081e302a417d935506e603c4437800f0ff2073c0bd8292818f1e5426780c91232245c4928915092e0f9c9aa87351b5e510a048c243099e02fc04486fb031a1a24378843901ca16c4091813501222484492890926ea2452048c0c701523ea4047c5211f55022650c8a171226288409c8a02804f0c541308027070e096498c4027862a004c008866f099e1bac354872d0c4e19a404794e9002209843378013099e1bac35486af062a521c04786690e5a189c31786ad00be04142da80850cea0fc421d808900a2009c08c83a70002073400580910281009e26780bf042a073c01383032001043e1d2821506ed022628b8699074a0824044410584c2041412c885905d10416042857e804f133c064800f004e043c05580a7020a258a087c4cf0192063412185eb051a49a443e87bf021e125c50480a91231023e18a8013002219bc26786eb0d521cb4313862f290e017c35686af0cd219d41f8808f0f261a2437883a301ca10e42d8809102460c54396862f0c4e16c402f8141899e02fc07a81350152248448c90a3122d04d65048a0f2146281a048c4cf017e048c07a80ab014e024207acff520223fac7d881ab1f7502464af896521462572047c6270c5e098433a866f099e0fc404785b50b62042c213950108721a3405f80c3026a032407a816f04a602440538146826b40043299016812305bc2e384990072113c41187d1012204d40558140828f05bc2e3889305ea224207ac1f902e605c444240c380461082047c1b5001e) (ReplayFast.packedGroup 6 0xccc8bd41898d7606241fd41a5825229ec20a4189876e0cf41a381890349114e22c845289bf10943ac44a38d5a4a82081c6b30dd101d60818075094606ec89a44cd8e1653a225bc6551ee912be19c972288bf09f41bd82788597167c165445588be115409444a9866a5a4a013c0270b09128e0d78074893f19548f543d18382070c08c42af8382070c32683d1055e0462159c45b014e56441fc92df0566143224ed06b09b2419a01ec2a5215500ee2af89b2806f00dc454803b148d00de01b803d11f5126e32094c489331a4c34a844f8c061e4a186c30d0cb64cea186ced90cae3b4a17ec6412d7615ec926423b8eba50820fbc641288a06f60a6849905f905360fb8653029a126c77c86450c8e3bf477784d9000a1144701414d829a06f47888efe837b19440fb414d829a06f43238eee837b053432386531de105360de849d093659bc4d7814d2b42190424d82df04fa191424489d104a5053624d966f029a0b7c320849300121914005825328e61b0c9a98712829b190426485390a66132c322849b02f6127c25182df2cde26bc13e8253000a08ec1d1844f01e2166409488dd0d4a0ae41ee830d029a5054342843f095253642dd44a98f3e3b82251c1bd0939127e0de95a1093b3ba43298ee483ff07fc08c449b83ee19543298ed2837b126c0de86450ca63bf224dc49d037a126c24f81b103765adc769449f89360a1c0c0449d8ca606f224dc1bd0c82511424cc6531d91125614383e28923194c1f1436f817e0dba244d257089f08cc32082df282a495413e830d068e06e2225c29d067d0dce124925683ef3bec3238ef107c6196c76b800b1d7e00240028ea71c0a56cc784844b06e63c0a0dec3e305fa4eac143826b071232ac65381830302091c1b482f325ba1f9c0fb81bd1d4e06640048ed6837b0bf43238ef107c60a1c134818103323b5c0058efb1d7e06f42278f0288ef196c77d444b86c63c4c1248ec50896133c1f6843f087210ec2398575271a493410e831b06720794770444b8c82132c26485750a2a4934b5d831b066e112a227cefb07c60bf4b0c8f0904923b145138ee904923b141b181671e2615d419c924c88974f4c77444078b5e049a1fec21d03b50dce32383731de10f9e333878724e214cc94d86a502ed0dce1f1865b1dae002c75f80092c323a9c0028f0908f2131c70242fd8c82511476641bd87fa110c22083e30c820ee47848373194e32aca228ecd27564904143818303020aec1c4836905e6091c407880b08ee1f8417e84c7146206f21dcc4d9152d0bf62638e0507ce0f8c1b982fd24820ee21f3c641099e0f9ca2f84c885fb190418d827d07c6196c32b82fd05ee0a1c1dcc0032c210bde13486c907120bdc400437389be101c1f542fd800a3b3a0b6c44b0882543441c87a510d60dcc17e871e822f05b40b7811685fb0ee417e87690d950dce36486c706e61da2225c7970f321b1a1f1c44b2c5a111cb40967b08f2573c22783e32c5e121e06483e7152d0f8e225962d088e5a04b3d84792b9e0f8cb1a84c7090d113e225962d088e4cdcb4041cd887e060cb4281e707ce0734027c079009d112eb3d865b08960014b1a444bab9e112c1f19635091258bcb3d94cd087e10ec2ba8aa5089d1226ae7967b0c82102ca6683eb087e133c21c8b230991121e002844a889f002cb1b444b8c8a3a5a223c0092c6a0f8e32d967a81cb1904a3f80e487bf14949c243c9840e078a1e3c30f00e50eee010830925050ede183830d2ecd0e9e2b0853e874b191437595f90d0d0e86231950087335774a8084892b1e08dca4681e100b201da1cac64921fd0e1e3208309061e09e21bfd26d00910de6324910086ef079421e837586365ca21b8c7710d010a46148871086df0edc97382d102310d962438128862f1174a80430b860647042c691b0860716242c591b885f706c4aef42f58ca2474a178c64921e50bbe32a913085d31624acc42d78aea15e2167d65104d10b363278d970e0e0a9c08383f68187030c05e42cb8b2a04a200bd449002d0b261438292853f09ec24a925485331114a6c429383760602148c6dd0fc902861cc80a0851f0f3c2b741478d7e051a036c5ad00d90806359871283f708040fd42779186232a129c2df1065092e322865e848b0d24bb44243adba438a02ac055048107ae15881ea8483175424d42278bae4be210ac009295507e611381fe805f12c401796e2839b03a400d41cb8d060f7a0e3c657227106d632d91648367196c32c9178831b196c8ba41738ca6438a0b8c5fd0bfe1a620b1c55f04890586252869882a31e6443c414f8abe299a0a3c0f309ba13848ce4141826646ac9b390ea82731db437341378ca6451209ad1450ca6454a099c133050a0a1c7ff4133ad423f02097c28504d104b6b62880c82231d642fc8754821f0e7c039410d8b7e2232082c62f0c6a11c2081c0751cfa06c472a40f78b4604a2078c78713a103b62fa85450c5e16da075d56907c628fa072c351287605840f140c989ca2a5a063c2e305ae0462061c24b099102fe14c829f023102a62d6942d26ee0d5437140a788b6191c97293e8814b191c22d94770fee0fe41fa84a308550276098802329f5024608c826f038e062a047c44501d9023635a808986a20fea042c3d5040e09da041c01f01ce236a03ec76d265d01b61ab943f024e)) (q (ReplayFast.packedGroup 6 0x133c91d4341ad8e12f426c81d5a89247e2096c561025a075411dd1a72892480419d8a310b75075677c841d09ea45ca096c5750b1216042bb8f7b1b7236d477b81d5234a06aca2491f909b24e141618df307da125c2a6812c83ab08ec8b881ef2c3e08840ea423b8d720d4c13d803d0eb209fc11d91f88437158438187190e1615d42c484db1dee0fb4b0b9243087e47e414295890c8a061c3b691a506820d4c10d47199ff216247fd4711850a17ca381c7032aea1c2e77c968b0e13512490047039ff23fecad38701a8923ffa37fc2c12d751bf600083988df7196cb3c440587d20fb420284cf0ae5052e0a597308cef19dc9594399800e0e62301c5af2bd20d54b5140df8b5e57a406f86028def116cb3846038d720d5437b86030eb51bde98283552776049a37ac22100c11bceb3886f32899037e2d7930506aa037c09346f38cfa234a2bfd0f3035640ba1e2c6b12ea615fc1e240bf817e1bb6353807c86971ae41a546d98f0e095c13e46d7850e574492046cf8cae468a335c5a90d6e497a2b0c65b0ac101ae03581828bb709fc2ed406b84fe01aa1d2c76d074915862b086cf0c8e19ac2eb46cfa54e1a82351ca2722c91a8632c972e8d3f512477e4361a0b2000c73c41d586c20752159c0a5056519ae6e5866a8d371db415c466b8caa1796a2492068bc3196490645db85764b9a2ebc655239d16ee641906700063a0a2b0c65506c647fa2abc23703c113d60f781d903060d8618d827f291d07d60f79356837b19ac0de81f50d4216ec24482c706c11266a5e849887871caca03831104f10d862b086cd0bc907d60de866b0b7a07d427a85bb0bb6175c1e185570bc20d8434d852328811a6e1b090b11a221b3c2c3833505264b3c25f81d905061cfc0f4885e8bc340ac81185870862002423c8f268aaf1a0c36b436186c242da1e1c5bd0bb613d40fa81bd078612d42f085ff213e425c2ab8aa48bff1ad494245e1ab46408a1e1c5610bb607d433583c30dad17760d494148bb707d444a81bc8baf580c8484561a136425a1b0c653218907d60de85bd0bb607d41b084f50ac2422484a909d219640a42ee84b50762150c85a85230bad177684e90cb217e0cd492085e08baf0cd42c38c188ac3176c0fa84f50db2195c35144f5801619aa0fac5db0cd616f427a81f5216a432ca6380090ac107d62de866b0016195c811852503ea12fa27ac5db037a19ac2eb9089217e002c2ee84f52052133c27b90c71f760a2cb42869a8baf176c0de866b0bfe1a7c2eb85dd099e13dc00580050dda42cc71e90271f7214a479146ed8de61bb436286571f6d1bb632b90228d8b0a2cb42469f8bb606f433590852106002c2ee9021099e13dc2948fb51e461b122ffc5db037a19ac2eb84f589ea17722edc66b0bfe1a7c2ed94490db21bb4143800b0cae4f1c81146f38cae38e2376c65721651b6632b90968bff06f42f5c6b9250906f636c85bd0bfe06f42f5866b0012194c86284b91e751bae3298f3a8bff17ac0de866b2892002c32985fe8bd706f435085eb0b7a07d406e8d5321651b9e41f883a8bd719ac0de86a121061b9c3588d530bd51b9e16f9255000a09fc71c829321611b8e32b852c8dc3102c06446dd8d3a42d20dec1bd0daf42f432990ae837b06f436c43c385be26bc98381cf800a073c1af41bd878619ac35085bd0dba1b842dd86d70d66190c004865328d23cec0de8445266d1b5e35986d70c851b8635083c30dba16ec37086b321364a8432990c52126519c86046e18d66138c84b92a1248242ca36ec66b05be26bc9838005039e12241af41cf879a0f3c1cf81cf28290f0e35083c30db3429c32990a0878719acad085bb0d664a9c36c866707ce14542398403000a0f0a36cd2a70daf42c484b9663050e0a4c367c0051c711b361438aab03051b1e26796848d8b001471a45dd80161772351d02309c65012350c69d0d3f430c32990b48b2f165c9fe469d8cae1944858469b800a38fa346c65721111a0e35992848ce723bc08c466b8a921132334c53302ee03ba330c46d2649197e18d8a2e8c5b1acc27b9483018518862fc852e8c371ad42bf949a8c2f23bc8ef947f0231183614385f28bff43048589619204917ce0c0819904d117ae84b8a01216516de10e80ee8a9319542a441778cd612940bb87528a93196c85843e78d620f9a29dc53d0a9114d635d84f724be526c07685350a7616dc318946307e64e0c21145e5a182194c85945e18836431a2eed76b01da526a0efc31b03ce077a2edc6572105175e32b90ae8ba3133c2ba976a8b7716ec84345cf8562494428393708b9b133c92244338352298a1d3c683074e10ca1b7d2af06dd172e35a86610bb917261ea92888b7f1d1c1004549a8ba526c170941f0f5e15222ded0b9215916ee329908289db13b420a457f8f0e1d9c2b4852e80271294009457b8982542a2b8c2852e0115be1e783d706b5158e1bd835a8ac33cf423c90ba8aaf161c2c69098899b180c266455188f2100a2a4c639286114be387948b0e2d120e3468684882b1acc20a859f09950fc62ba96a687271294a3b41538c9613d41c9815307e10d9624183648a3b1894313850c810f165404344e9887210ec24082ca89cf1aec1fd44ad895a362a272c4eb0595138e271915b2c9e4242271c4e509c60ce48d744e5a12e0cd485b44e3866e) (q (ReplayFast.packedGroup 6 0x111e239939488130cd49c343e78a2a18520bbc6b702ed0eee2ac881681e70f9407940a18bde02821d6c28b2c410a7e35a829e851f0f3414742b38c8e0aca1c6c65b0d410dae2e9857a8103020429d408788b2021a18ac0d90775072e26081ca813b02741d640df8c06037a084c6b523ad005e0bd8016818b17b406281091099093618a88f0846f05bc44b422d879a170a0e6c6b30ccd04be162812e835f51ec15c41998672246a0a6c6250b320efa067c6470cf501d608c822d0d4e03ba014c2ab0051005e32d80170caa01d48ba86d70bc9005e32d814d0332005c32a8075019e47fc12697272572481a0ccc0750ac206640de414d802e001c03a8655029a15840d781bd284a14541b59068835f0ccc55482852d263eb20a6c65500ea033c83a86db2019051ea249188827703a400c40758cb619548d4813b002e051c03a84090d725c9c93c81af0cb2087490487870c3619a41f34075802e15848fb814d032a000403a841b1ffa3a1437a920680eb49e47f880750c56111a0a6c6b9036205340008ffd24f2111c145964d039a3a120a3c0cf23fd04ee32d813b2cc2051c04541978ca23bfa0a3c63f0ac2178209dd679019f196c32a8017019e0e340008e8519060a1c0cb40cf8cb619548e786550cb6005c067813b046e511a09dc38d02763a1495c85e48277125c77d84450276033c1c68561000641a40d5806b80d65a7c0de413b871a1c447fe40cf8caa04ec32d847f071a15840a381ab037a1c4477d80cf1ff911fe32d8655022645d223bc65b0caa191c92b86592411063632a818c871b19541c684770caa196c27a80170ac211fc0de937704fe00046418e8488ff16240288609086210bc247923b097e171c28f851908fe20946e1880c829b053432144f58cb615848fb44778cb619540a3c017000e41a2079c0f3028e136c8de436b85825064a2842fb8cae39da133c24504af0bac9f78118819f17cc13f80ce844b169c0ae812083ab0d54a8841af835e075464141b1938e1744b63419d888a5004b63419986665b0cb4740178cb6160400b4197a696481a089d77b032e566a00bc93504ce005a036c65b0bad005e2b08113037a095c00b84f503320d5c036819d024a15d41128430833b5134a1f8357033a55ec32d8fec833306d400bc561022606f400b82570c6e1c4417d85f304fe0a1c0cc80bd099e0fb421f804d03ce05fc0d89187049a463217dc5f304fe0a140678637033319547ee40cf819e02f418d84cf04da0fb40cc843f269e05fa16bc5ad284a514409280e10c250676092811f019e15d41d584bd078e53f2067c0bd2826049200bc257033a095c16b836b05f60a142b08113037a11dc0c1801703ce5134067447788ee45aa38cc13d2655005e051844503060fb40f384cf289a50b400b436b84ae0b5c1428561022606f438c971306d63c0a38cc28506d6060cb4f917e88ef549ca2642d784ae067416b426784ae067611093d103b617cc0be826703390b5e16b865508ed01b61ab85ad00da509216bc2d704ae158408981bd0d3e1c64a2686550dae079c38f944923d11c7e222806a8e331584089869f036a15840de844507da133ca16865b2d3211141f684d9289245da16bceb92e260b5a385c1e727b50b5e2b096cd0ac2044c0de86590cb63f5c7f6900106ae0b5cb6347038c3e11b401280488db30d5ca1f8125023e169c1d587e88dab047c2d393ba8d4702f405b846d0a01188e32a838c84af195412b838d8cb646a212bc38d0cb6158408981bd260a0d540a281950d421e1c2bc82570aea31d21c6c5612d22158408981bd0c7e0d5435c8655242649e4942962d23b2136432c921b282215e20b6c44302d901b61c6806c8227196c0894409a6ca01fc322803d054a188a089c113125504b632386e88227196c08986d5025a196432a86b724121a8c3c384090a7a01fc29746d58cb61b540d786550d424a9c7fe862b07c51b5636c86d48dff15a438746f5835e18aa0b0c78702c203ba36cc113025a196c36c46db850a4bf236cc65900065cbc32a86a38d6e41a437f8a310f0e4a9c28a86db240d1a7e32d965c892f196c24b41138cb6044a17ac2f5239d044e2b0812d0226598451f969b0576195435b810b0bc241a4b5d851509921d1c3b386a08bc314ec35041138ac204b4b2e865522ea044c23986a10bb70f9c953411384421bd40ed81130861165e35b85968b7712942454581912a1a8224fc6550cb2471224bc5612cb90f1632a8e98874b10fc9f043538cb2127a096c65b02590ba60fe81188477195c8db412dacf224d42b0823b02590b0e32a917e84775974161846d04750b0eb2e82c305d2082c9d186550bae0c6c8d495a704d6599c13f86ab07490ba6b3094492cce569c35142c3acba16240ca86b9151e5a24110843103b611cc350831b0db108ee1a9932483ab176c0ce412d83aa04b42f5823a83ab04b42b0864703aa16242f59449092e0ba425f85150b020b0c5188287030206c47fe9069078a48222c0d1a9096f4a9cb2d4497a54e17820ead2a723f649e48d282c303a904b60968497029a512493c92a71de63b8c1618ef4892f04b425b812d092d13d632a91d8892f5c4c8b2841d233251241b0d1d1050e28c4641836086830a2c9eb421b89b61364804412d8436158409683411df25b1c8fa434186823bdcad3869e86a7) (ReplayFast.packedGroup 6 0x1dfe2678a6d003d0106020877f21d61fee8d4800504ef466473682770376007ca9085ed1fc51dfe020877f234e1fec3fec0051cd91fee8d4841b235643ac149827f247e4d9a3bfc04122b623643bf94b7212d1dfe8d28589112a1cb68d6955f0016412a38fd359097646d426c919a8aff414c6e590488aa7467c6e591c28083010486f855321e615fc87e872d21fe0014723871f24951cb62a990f30afe43f4119943f2106569c3bf471f86f251a414c81f68aff0d8c37990ff0afe420a2a9c5530d8243fa2a9c55321fa002c8178233287e420c2c4955f112a44122a9c0a50e3d01062a980411fae0a14002806b80d6397a38fd34b02825c72380ce870526481a335ce83052647fa2a9c0412af61b5c380449bad0a165a035c29322e901060358041093645cc005903d0b9a22548bc406b8082126c03585530dae002c052906523f2173416391fa8aa7010424d806b0dae1fec00584270ffe154c2c4971b2499154e9a5906a80d71b5c38440418936010403587fc86ef16bcaf481210c0a0efa035c00500d60ddca348eee86ef0ddc0d587ff0de651a47614377801638b42f6906883bf002c75e406ba39a3a0c2f691fe808301048b28f57000a397cb9b91748083126c02081df00d63dc48e586f3000a428473c813f00f6142c02d8473043a0dda035c00500d63df47bd81ab0de63cda035c5530de601ac0d58e392e6e42c22a9d1f51d0206ac03d81bd287e0d5c10e957900b50b167169069117e5afa0efc6d7001619aa035ce832e6e47fa020c49b00d61cb402091cd0b9a474a020c42700823df40d587fe8083111421380a3008206f4a2681e70e3d01061f483ed0aa606ac09f8dbd24060b149e394050466077c0658283065605f443b80408e5b1cb49f247ffa96e06f23fdd4491f011cb60059067011e19aea24906a80d719ac0359449000a1fd2035c427088a01ac0d58f7d027e1e1c3b284730a160014741467980163cb2335d3e5254e002c833808f0c8a41aa24dc49b0cf219ac39691f923ee0a1c14996ce8cf3126c1b191cb000a3a042f691f68b430d8c0de45978016419224dc5970d6e126c33c84f724be132405c85a1001621442a246798b2e126c3fe86b7249619e4119800503ca1fec18d940523a519e692586b7001600143fd905889371adc33c849b033a459224dc42724961e1c119876501de126c2dd47f59cf2473c16491d08cf31adc08184f70e5a132405c8679154e001485245978fea1adc94284270b2e1ff4925878704661d943498517093622aa3fec00522ca397c2f691748ff71b5c95083e30bda3a1a3fac7f50ff3002c3fbc7a920d91fd692581f7249651a48bc93c7050e59f23f9d1050ca20de23f8c6570ca644623f6d6ff235913369428693099a1a523f5c6532469111e2c684468fcf488c32b91fc8fcb1e84b2b47e18b3a05d40924139855604e23efd68d23fd1f7632b8653244d1f6eb8191788f2b148c3ca47d98aea56623ebd44923551f5632b922a8fa7195c8e247d18cae194c8e247cf893a41623e6c65723251f2e32b921e8f934d6420093e68f8f0f8c95347c588da4c723e1c6532451111e22388ce8f83195c84a47bf866a27f23ddc0051cbd1ee632b91f28f6f397ca6c91748f6b482ca6c8e8a8f67195c8df47b1888a53323d6c15d0b6117261ad837b0b911eae8fc8587241d1ea632890688f4f194c8b047a58cae411a3d1c657242d1e8632b879f8ca6486a3cec6570f291e6e329911a8f33136ca8445b58c8e16d23cac65320f11c6631886350a19034629280d10e32557a34dc3830d351e16953973e8f070874030478185125a122bfc00b0afd1dfea2491028ef31374ade4777801640ba319c6bb06a218cc28894dd023e168c06b462d8c5a14d20d7c3510a2255f40d7459389ee164c91f47758aea02ba229c065008d0f662d580ae837f13dc1ec81bf0b3e114a3b9c2c52be11dbe31786270b611da623c84c68ec75daca6b945c8ebf0ce439f475ba80a0b14294831b26c60342030d36300c11d4e2d5957302420fbc19193508e8f195c87d47458b5e04823a1d6110c851ce621f93248c0314f492e41cb8396151430081208e6b011c031811e8e6702f42c9c0b9061e164a1dac0a507691cb632586ad0dd11cae27b93248e53195c88a45e18bc209f2393c6572239054e22d808702a5120e24193a283ff08a40ff44e988aa13a22dac45b2b221fdc2da8a7b07f11c86ac696748deb001c0b24483a86e118ca2395d90416089c24146dba23a0ce48444453887202e4468845289db299405784ed05951b1616586a189de10520a9c15328ed19a61b284550871199ea3b80a725864fa230dc2331ec11856a248fc88c274a241ee93c2809f10fc09f924d0852013c02e45cd858a14942e684ba8ba315d4421457ba8d23b9a262c4f50af50b6629382d90989170e2e182850ba1105e0f384168c13138436246038b56059a0efc17f03be09b22f7d0e12db244322f6c1bb0826020a2f2c2851389097e12f93c28bc309e422f82b9079a0d7a2e8c28921ad170e7de82871fa10f1632c83c48b03195474d457ba7f643622acc64f23d514ee27c80bc81c7084407144f58cb2195488c44c5aec2046414d833d26bd125e21f84450d0a08440fb448f83ee190a23fc473119d116619a81d904d6079c26243f18d5a4d9427c864507e1)))) (q (q (ReplayFast.packedGroup 6 0x14c02580cd087e145421687170e2643f43c687230645006686f833504d609fcb6c91051d9201ec6a980190266039c05b40ad815602b487f90eb1c8e02c40a9823303ca0c6c1a6826d04d60aec13f81a703720c4c05b4153801640bc7e0823303ca0c6c136826b057604cc0d3841b035243ccb419100815b02ac02080ad21fa0c8488340b18156010488380ad21fa43ac7a19083066e1634005924d205d02b605580ad21fe0b1405580ad21fe3d0c020910721d6420c005902f066e5af49268775220902b605590eb001640bc46c90f3016202b20a0c0c7034d02c62e68dcb220a354c88140adadd23f02055c0ad0156054c05880051cda07b48cc85ed235102c605680ab1fc6001473682232332128c8d58141294e1384058862a844702b405580051cda106c0a082932351054e056822322b63b940f7800502a639b2146c5ab0efd09de24283be844702b4111423781724cf405e4223800a39b4a5d81e702a74ecc8d440ab808202b48d38f67235e054c8ad80ab234a161c6c28d89086212fc239847508f64bfc21784cf0a96171c21f884110e64c948cc84d9051a1dac1b688ce807f01ec0f7977b13fa587cacd93ad007e087c111832505f2112411b4153815a010405591a5234e0c848d740ab8156001405680a504ee46a2055c041015a469c8d78fe302a602ac8d2858725fe55d4acc842f099e46648d5843f262502ae8ad87fd234e02ac194d6e9233102ae7b391a7076a3b946c28d89032a01ecbbd89fd2c3e07bcacd800b043e088cbb293b3007e412c42380ab2851054e0568041234e46bc0a991a50643161c218847304661d9432f81e482a702b47f191a702a615d4aba9599233246ac163872c82a702b48d38fe3087610fc6409591233104be11f80a0815b01040568f852e6a3d5c19a800b1e5a04bc6a994051f0504be05680412e6a3d5c7c2833524823e02014c5070fde02f401480b8815b001405640b3899e02ca056c04102a65cd409780ad06420cd4a3389fd07e23bf40f6866b0fe90c860a997350642128c8bb82c922e90c8602081532e6a04bc72f8335248216da18ec00b207904be8bd8e8b1baa37440ca800b20de128c2b8920f06520c7414393e327560b240c18181107e0bcc12392f4815b164c3538195050a002c0c1818104d2091c1799541015a0cd4190832d1ada397c81e880b052604bc42246a79fae519c2518ffe8b273a2c80182850f0915c692084d78946483a269c4f724be19041fc438f8d5a13e406141ed8836164a0a9c00502a500be017804a82a7135c02081532e6a134c0f68e831ff645cc3538335240227f477c87c523fe17b48e641ed89ae01040a9973509a607b42c38571086211cc1c78335119d0e3e97f8587085e171c25f854b086211ec23a81950c1635b47eb8839107621ac146800b207a173441f935505250a362c397470e7a0e3c37c828c8ae3161c72f833508fe10c226bc04102a65cd4269920520063a2c005906f0b9a484490582c92cbd07b60ca91fd1b6a36e47408ff922e20cd4a3381d913fa076c8fc81e903da3bdc111826b0f8a0a048e5880b0bda002c42296d920c9134e3f987bb09a615c48b944d3850a161c1348183030210c4179824708ea11ecaa092ff015a0cd4190832d09a6135c6b6880e8fe747f42b891708f770a1474587858526482a3bfc12107de0efa0a9c00502a61c2623185f08d4f519c8b9466b8d4e481a162c5ab042a04820a9c15300820014162920b0acf1efc77d42c5858a19443df8e031dfe354c40242c59e02200474541538cd60b148b987bb22ea159c149828702a645da335c2c5000a19ac8ff86d70946481a335d4bb0dae079c9d98e830b6f128c74342c5902e001416285670466079418d94bb03ce09ac142827f2766473c7fe95832c25159e76e91752e6e4592162ce791c06372c74396e91c42354c0058e890b9a0b1225bc1ab1f5d1066ac1950882ef1064322848280830104875804102ee1fea19dc67b212d05de02091a90c8e12da020d449067601042b390ff0d6e4404925928505e205dc841942d099e20620bbd24b0fe607342ed87870a6605dc2db968e8acf0cec2b390f32206136440c91008acf440432387848677512419d8f811efe0a1c14996f0867719ac020856728920014384833b05ae47fa19dc2d71d060cec1494709a89206f43848005100d1c2600283330e12490490347098c8e492c74182c92401159e2b380052892002c384920720d20a1ca1083df0c324822384d66d0d4f1dfc74345678e12159c00291cf1cf21fd49d986450eda079c9e186a70d01159e384861f08da4c942b38005084612c40244709902a1c2477c880383ee492a384c041102a1ffc38484a310052056020866b1036512440e8efd050e205240ec1ef103a060c14391d1088a4eb4b86481d910e47e240dd34b0082206c77d804110363bf414382932d6d206e0f7888710070014401466b8cd6512440d836321fd206e8809103102e43cc26c881988a25c3a40bc0050ccd204635894ce8cd75124408800506c60cec3354811a892001440848159df63bbc26c8ab09027002c835481191b21fd46e596130e02133c6e2952c900f0ccc4038a2723a2481c3bfc70108a206ec209827f0efe04ca403d2411d0d201640182870526587c77d4803a40e3a1c77e88018376566a3ffc2872c3d) (ReplayFast.packedGroup 6 0x87c11ac4790ca6131c8cf421f9cd64cdc22294691c01046e737919b1596133c11d800b0d664134265813f0aea5c6c08d41ed82a600e400c81bf8ca61a0c3e94153807200640df81ed02a646748d8840b29ca15ea0a9c1530e3e148c00593f7247641320f6ce6f1cea39c4ad38e6a837f00e400c9605003200e43e8800b112a0c0c552904d0082415a0a9d72123690286050803902671e9c00c40a18142006401c81178d7e1f44248934c8143045c01c801911b202840a981330ca62b2c28a8657099e132435991c482a751a40a0cee3019a467a08bc019007223640508117233a51a40fc840b1dce007432b81a9237e08cc5fe8140822f028408b8dcb28d23b8c0668552822f4684099852301eb002c2bf40cd881a5afa050ce75014239ac6e58e710cae39dc00580af046638a42ba81e506364932050c0a11ce206fc555858503050286a5d800b03ce38a40c1827f0276161201cc01900721bac01c97350032033407a8117094603d408b8333032a5124b47936b047e054c7cb8f87046a4e5432b80a10e7d054e199826b0f9209fc1428f1f08323e3a08bca27153503d670581171ebe03d42518f5a81eb3d649ac95b50b1214542908f2b1ec21aa417287af0e2e3d8c3be923c819b03d425180f500725cd400c80cd2892054c0f68645269a195c7ca41ed835619149a686570377002c799415382a623647b94153866609ac13f828502a63de420c8f1a82a7116c32b931d058e3c92066cf5b019a192c32b934d1ec103d601c9735003203d40a981bb144e385c20594cd087e51ac7d089c511be0a0456241bb8666490446c8f7682a75cd401c8e0b1ebe045e143818103763d7207ac0ad01ea0f94513800b02a503d6199924101ea3e4c7d08aa32a2503d65138f770c8e195c9538f9e819b3d540d580b380163caa056c6531eb900e605684a3007102c69a5960880730064b9a8039037a02b4058944901660104b9087c2816751240598d530f4502ce199826b04da0a0c059858b262a544c08b873f043e217a059c6571aa6488a058c1bd016203d406680b281eb06f405886bf01ea5c840a340f5837a02ce8be81ab001640fa058c0b10166033602080f4816745f48c285e5138a3f6413f8418816302c423c934b27ce45a2058d34b22cd02b600c8039037a5cd405880cd144e02b405981ed144e3a34910840b0bca271446f9009050305f404140b38922492a056c0cd144e02b405981ed8082194c91940b3a3b6191ca9d87ca815b289cae08a270d6e07b423c84310aea497c26580b3015907b694291da819b5804143818103524eac15d80cd034e002c10e96392c7902c600c8039037a5cd405883e503da289c1998281015648542a880410cae09b428a922d13f648aa140c1bd144e06acb90800b20e107b63058143050e49049d5818303020cac18f824705e607b48be8e631aea102c96e94e5145107b6ad38df3081639820a1d1812312015c73340b1803200e40de97350162289c199826b04fe0a140f6814305024854020922c85035c845139009083248820f6d1db2e42478a0a1ca270286587495387d482875c843238657254e487a07ad721231502c605882872756060415d800b0352069c10e85372e42033673082c922fd02c68c09721231100e601c84a3019a02c401c801901ea050c92083350ca60d8c86241439c7a5334565843f099e51ac86487bf0cae3b1c8638a65082903d607a88d921520b2485340f591b238da066c0b100325cd4b0140b1807200640588a27019a050c07a840b0666289c329826b26d60f8c142817d0cae54ec041901a8287128c51386570ca60f8ca9d88d923dd033651380cd01eb1ab42488642819b289c00586531c660f8c3b9953b1d3902c600c80392e6a151c0588acb299a133c21f946b019a5d6c2ba86532322002cb579042819b151ca66843f28d60332058c01901620d8c066c00b019a0a1c16489c5232103361b19045232a1dccb578775232502c620d96088073006401c95ff0072236400c959d001656dc3299349204900e646c80192e6a002c06680f5144e0ccc0a181ed0816533421f80b104d60a14329843b08724dac1f1857508e605f49a6924d0806020c01c40b1944e07b4058822283db478cb0e905b269a1dcc8f241439d2638bc6a987731d2903d673191692082533409f843f087211cc28597571dbd033600581ed144e0ccc1358285028603340d5840b0cae02c4329936b07c605f49a680831f6102c62058285144e02c4041817d26d503361998281019a195c6a99060819b0ccc135827f027e5bbc29194ff019a133c07380bb1aa603d2140c26b04fe02c420c865723e247bc32987c6828709ac142828104fe0c840a181ab1c3610646a98657289241fa0a1c1431c550c8673f81ab1c6507b600583212c1206ac56584db03da17b482143219c4e06ac72e4223852648920f6cfd503563e920a1c13f154a53fc2918577028603320dcc6531f11054e7bb8f9303563cc209dd58329fd04ce20594cd2d4a100a058cff3096e403a056d0090082194c80e95c9249502ae749840b23c5015e23c86e080a747c49a687b880973a6c20591ec808311e49ca4019800a02ac875800b205e010488380ad21be0cd47a18e472db2076c0ec9105043a079c967826b057609fc0d381a90032184c7e0813301d204ec354807900ae)) (q (ReplayFast.packedGroup 6 0x148c2f194ff00621542029c52329fe4fac2a8401b80f6006402f80270142006ca248645269a195c8f2922f1d2a0cd4565826b2a82133c13f80bd2021006ea24801b0c8a195c029833504d655040ec817d269a47748058e8f0816020a029c6532439006ea2486bf0c8a4d3432b865300360cd4135954104fe002cae590792692021200dc6570216014c75094cd003610fc2f88f14816315d455240a1803201ec02f934b1aa6236432b87e70f7e0cd478395410f8a402a03dc01900be01ecb9a80a12bfa02ae23c84310b0e07b2050c6bf028e11e42168487016101ee00c807b2e6a589a03dc019004e017cb9a95fd0216195c329854700f65c14163916b018a3b8203dc01b00f645aa042ce310276388a03dc2c7231d017e02f8085004e006454d823505ae194ca338f9c80bf006402f802701de0064013808500be01ec23c8061086210b42ba843f0ca6028432984792b82131c74b40a189a64052030c2850862060c2ba826b0636074c030407b8032017c01380ef0032194cb9a918c80bf0284042807b004e0064055828724824eac0c0831b066a0aec0d48653034e002c90e94250b5a017c09340ab80f606dc00c40a180f602840f8828705265cd48bf40a180f60282042c01900f60214055938103722a6c1438183030209a4b0f80b30cae079c0d482bb034e033411593c2819b3ab475581f7254d02ce2c39441080210c2055c085015602cc3668f5a8167021405580cd0d9a02ca066c085003201ec05581b90cae0a1c0c0826924822a940d482bb063615d42c381a7292e3d8c2bc861a81575cd47af4085810a0064013811708f20334218842d2b82110424380ab1d2637a46f282230aa20fac142810c822f0064013807b010a045c0a0865323b20ee49094141a3b648547468acb0816133c10d81410e663c1208bc11708f20334b9a814322d907c63668e60822f0654050828703060604134824705e649041c4836903e2045c366917c822f56cc08b41f18d9a459a08bce7b18fa31e4a618808810b021400c807b004e045c92083350ca603bc90e8647254e1e8208bc01900f606dc23c86530862045c91285872465045e32b865307c6045a0dbc6532431045e9539230810b021400c802701de01ec00c96270d9a0212077c479019b490418d828704d20aec0c081a9086215d43c181a681435cd48c04085804e006403d80852e6a46248c084b92329021644a94b70f9901ee013801911b201ec08a8085050e16ac0c0826903520aec92081a700160c6c09383ef1e3102160508363022e03d404240a1819a03bc05081158b565762050c36301ea0a1c0ca80a10dae182c6ff8c710306060413481f103e60bcc9208653065a2022077c5ab058a195c8b7860111ca0efa066c0cd01de03d6a66843f26a103362d583d923de1d6c08a407b91b2009c00c807b019a03d40db9515270256cca338e18836f3e843df87091d5103d60669671087e03d414381b71b96533470941b78b5e587caec8ea281eb59c421f8e17299a3dda066d7351eb6382c7af95b31ea901ee46c801901ea01ec0669241066a194c8f683b92451033600c88d900f61c240db823f2b661b3476f80cd230d08fe1dc86d71cc506de0db86cd1db603348b541b78dae397203dc07b01ea006446c802702161c240428117036e48b43df8f0a836f006c9a4800b1d81045e70387bf1d3d02168f887bf1de501ee00c802711b201ec042801911b208fc062d4cd087e17c2042ce931cce39fc04296e91c4a08dc00584cf29fe38ca03dc07b2e6a462203dc0ef021608fc08b801b881601ec00e94cd036e582c21f801b087211cc28593a108060e5c062423fae6a45b208ac00b20bd03d646c80270032045407a9677050e587c0fb92a70cae3bd46e58f0c81eb59dcb38843f2bd211cc3798287047e533407a8eda847f39746e58e62822b009cb38843f11b2006411f967705020454a668ef2850339fc32b94f10f8e3a7211fd671087e1bcc73394cd22d908d636680ac83db194c8c841338b4a5c4208bc6531e1d03d69d082690302087462f40efae6a399a050ce690dae3a7a01cc6c5015d009e01c8133003200e408b80390032009c6094041880212fa013c0270072006402080a10aca08d4b2540418142009c01c80190d82195c34191c9008246da050c0270072006432991b32e4246ea013c0a10072006407780271c1a23647b294cd087e51ac7b788df03da03d2013c0ef014200e400c88d9004d087e0059050804f159401381eda86e1204329919f0fa22b2c2678414804f03d49d9818302fe23148cf80271dd20fac267814081eb07bc77481f70ca254ec77640ef8072006446c80f51eda03bc7b440f58072236400c80f52c09050603d961f2e32006a07ac1ed028257642ba8aa501e90506462821f1be6050210fd1c323425cdc77541ed9cea0ee47354153aeaa0e4c21140a180720284099d09b0031028605080390237304c00c40efa83637cc7b240a180720064050811b01de457423c813322b2396c20580c90946457a099c0412696458a077c13301de087cb2540efac9601040a981ed001603bc82b91c106162a92077c2330d561e1c0778765094a122c2fb81712566004438741ed88f21b3c20580c90f65054eb908e708267106cb25804126965c848e0411b8072028409980190072054c0f6811b043f) (q (ReplayFast.packedGroup 6 0x6c00a801901a201ac00587a880d71494aaf806b0976133c26d817d0b0e5c5c801417dae2e3fe2068c00b0f5200640be930506aa0aec068417d8032006c0f992788237107400c406b87be1eacaaf4015803201ac00a8f7d02363d6c0be81bb1f2905f632b8f7c802b0064035801502fa06ec3ee417d802a01ac00c817d0376480a0bec06b2805005600c801b00d60054afe811b89121f72062c23317fa08bc1688499023100568b982330016014ca5d81e5000a419c85781e706363a0c09f924d0aea10f421d817f08e610fc02e801507d102ae16f92ad02fa4b9a035c06b003600641dc80ab2c16002c3298fad20ee16cc0df40abac32195c05586b50d5e00149a48e9c815707e432140a18cae41fa035c01b00d600640508dcb1f0102867bf80051c1e54bc57f85b31e3901ae08d801b00d600640508dcb06b2204a050c0a103760d646e584af01824834859955f0aea09dc21e40a19b9603ba035c11b003601ac18e800b297600140f380c480d7006405082df0912001492a827f00d5028605091792422014c05590b481430284111955f0aea10ec002822b887e1eda111c053297600140f38e39276642c208dc01b0032046c93c81f90cae002cad0835920f2530c83e41f98ca658641f1411b801656840fc8f831e5a0f7c08d41f9801607e41f283590f9e584a0fcc0df24f207e40f9c3df03e6598a0fcd5a106b2372c90641f38a4a0f7ca1496bb2cd60aec2ef92e704fe001438041bb8d6a06e616f81b681575424b918dcb09b60c6c906803d2001028629296bb097e0f7c25d82bb0b16136c90785df2005017e005906c80a708cca1d401b8032017c16f86b50036014c244925504fa09fc18d80cd2c11017e02980b30035014e00c85ff00361f7400d80190142236402995a1015606e4329805e8157006435a82df036e0064ad080ab2c4d014e00d88d90032014c94286b90cae3e347d18587154a06ea029c01b11b2191c3d081bf266e10fc02941f1801641ca0f6c5ff003106fe005879c836f495413e817d84fe051e18d80cc81430064244801b003208cc20e80a1287606f432b800b083a1e5432995132469046e1ac8f808037006400d91cd0bfe1f7a08bc5fb02d1006e00d80190d6a122416f800524aa09f413f831b00d603360ed8181043a177200dc01b019a0bd2077c359241d03360028667065e1f9497f8587099e1ce421740c5a0d24ecc71640a1803208cca1d85b480af0ce42c596b9097d006e00c95a10bd60bd200cc01b00ae43bc00c40578032006c1ed801b00ae028406280cd0032002c002811b02fa045c0a383351a6e3924077840b0d6607640ed83eb04da09ac26783911b9e132a0a3d0e10ed2390208bd10f0ed2394a062c0190036033408b9351087e0f6405080c5036e002c0028147299a39420a3d0dd066a051a0dbc0190036033408b83d900ae1c9a08bc019003602840668057022e002caca86b321ce02bc2ba8653249a1d0a050c0a10032006c06680c5000a57acb23817d88f2050632984c71c99045e00d8116814308cc066805703ca2ff4050814106b902869a883d90141051e816865721f60f6405797292101033600c801b2bb6006400d81470236015c0058005019a06dc0be9030836f102c29185512c8d05f625c903682a7195c0059034828f006400d811b0016576cacb800502874d24ab84141879a0f3ca75887e8237006400d80c52bd5015e06280570032006c08d81412c8e11e432984c72b89050600c801b2bd5046e1b18057800a046c00c801b018a57acaed86532216015c726413b86663714135411b800a031400c801b023659c421f865321ee5334726411b818a006400d865321ee444484381ab001640ca08bc7f1003103d63528422818b031400c801b0c8e54ec3f840efa21e17bc81840cd9ca612e472440c982a60fe2062c0c50192033400c801b2bb5033600c84790036531c3cd40c98032006c32392a70fe1031600c801b11b2591a059c6570ca647aa00dc0050035021623c8487266d00fea9d8afe804f4a9c74c401b8036046c00d8019010a009c23c803f2b7e131c2b2403f807e00640138479003615942058653019246ea01fc085003656fc00c4027810a006400d8027007e02cc06280f52c9503168cd83d90d9d02ce0598e6e807f021400c801b01de00fc06680c51aa608ea062c01b0032354c3d98d530032006c06240cd9aa61b3a01fc0190036021407795bf007e46c4ad991b4807f1c2400c802700361f44329813b022e042c0668d91237a4704773915f0016413c304803e827707e4b7394bb0466031c0f393b5034d045e20593392ce1043633b92a681df39ac0778d5305f503be73883b91ce90336005934920a1031632b9349019902ce1ec82fa814352ec119867503ca1a4cab1834d089d021600d8019037e006c04280b30032028400d80c4819b002c82a40c58ca611e4a6391c68167191c953801900361f42050c01b00322364b254085ac0a0062041c40b019253342008da480bf02cc7ce401b8036017c6a98afe80f706a49484061a69a2bfa00dc05f0946006a018c2490c85006e00c802700be01ec00d80310cae194c6a992268063020c23c84310b0e15f4216843f0d7e018424380851b6600c40059062810b192c98e805300163eca041c479085a10fc21885752b12061c18d8c6e8063) (ReplayFast.packedGroup 6 0x117c0ed821d282a06243218d5302320de43bd8261092e536200ec0152bd6006400a848902e6006400a801f003a11e400281412bb5007606580052c8e0dcc725840b000a392c16f86b504fa0c6c0ed83e9043a10fca0a843903525d5c00e8eca803f005400c805f0016007c7a08f29000a38247a195b329fe3d2c26d85b31e2d007e00f95eb015a007c04286530185032e16f86b508be09f424495a1039d030e0028143221502b600f800b24ae02ae3299610803f1ddc879848905be1ad4002827d1c8e0c6c86f81db043a50540d4910108261144b41801f099e039c7e040978cae3d0a02fc05f002a1fc4882405fa81a005600c8015015659bc16f81470156005400c966f02ca025c29c805f05be4c1c0568005063626bc35d8d53077e130406182b907fa0622056c4890159025e00c80ab2b42122404b8014815b02b47ab40ab80be2bfa03dc41d01d9017e00c801500f6033402f407b82a2006400a807b0c7e02ac35d8643006202cc3f281b103ee032c002840b07d210fc026975728c20914337862916fd032e3298657000a3a6203dc07b00161e74055407b8032005402f80ab0d76032c0de864300f61f92065c36301961454294945d0aea14b492683390fd5032e1b186e303a2034202fc019002a032c02f80ab2cde1224078800b02fe11e425182530f1a2e5c1df4151803204fc00a41478b7e526a02fc019002a032c24482df260e59bc13f95a1135e017a065c0190196014cb8280aa81db002c35d823301de03b4a4d84fb286217e43b240efa8ba05c43b140cb819603bc00c8015001602ac06287a4827f1aec94240cb81de02ac00c80150d76190c06281470a2a14a4a4d945d212a465c2678575027e493418d832706624c1c9af82bb04fe1b9406581810306464c12386c90ca605420a3c019002a03bc06280ab01a21f02077c01901561074b8240d18d765aec15d9767260e117c13f835f03020e7c61040ab8032005435d800b01560344077966f135e0b7cad0800501e2165c9838e2d09464a148359059045a094c83481b106be1b0c2288ebd02de13847d440ef801602ac3fb40d1801612243fb40ab8032005407780d1015603340a3416f894659bc35d825305be4c1c1a48005135e002c084811905d6030c0909273008e124c25383e081cf039c05c40f185be4c1c4d7966f0d7600c432180f1052244da0a3c00b0d76128c9069209000a3a2430490010186133c22840ab81a203bc00c8015001602ac0a380050912397c251917722ea18242288fd7099e06da0a3d1790466511c0d88efe81a3005400c814701de033406841478032005407786bb250a474a068c6bb01560344244928522c9034606881b9084e1aec8e991790466014c29a81890c8606f480086170b1a184477f40d1837245ec244921081570344398817d0d7600c405584890189034606881472b4212248bd414786c64842077c019002a051c0e980ef0362002c35d93570ca2079c77d84a3000a481c74286091ffa046e02695f9018503be213811b0dde03bc0dd813f0b1a246c9ca82bd06360c9c198847508f605bcb54930726be110c15d827f2d76032c0c181810a361be417f82470e761e5c40740ef87ca109c377800b0d7645ec07782150466014ca348189037a3c04905890f027e111438d83ed1576133c082946308e2526c314854483a7005400c86bb0ca24a148e741bfa85e0cfa0ddc1bd00a61f6a0dbc3bd2935051e00c801502361bbc0a387e483130edca2941478d7600c434e81470a560ce4926857502cd051e37787db018b062406293dc823718fc1b181bd0236492c0a3807b8d7607d49ab81f7036e0aecbb3930704fe0c6c0c0807b03b506de0f3813f2d760bf428a81d328ba016c2ba80791bae10ba0a3c41d2e05046e1b1865123ed0336b3782df04fe051c98340aba2f2025eb3789af05be09fc983805f83020d7c0d4839f2829005602f80150032025c35a82df0fc609f413f831b019a1224afe4097802a1f7402f406b812e011a02fc0150032017c90186b505be12240db917280bf0054a01401ba6ee0e0c98186c32a31005602f806b002a002c9c74015802a01ac02f801b0032148c32b80ab0772194ca2083e324ae3e8a055c01b00d6195c02f80190d72046c1dc935701563e7c0f386ed06dd046e035865700be0064ad0841d1ec10056035805f0036005400c811b1f1a001470895b12b663c7c2d98f8a8237195c035c06b00be19e2035c06b0032017c0dd8afe80d7017c00c806b09123d5a035c05f1f06005402f806b1eae006402981bd0b12557a035c05f002a3dea02fc01b00be021400c811b03760054035879f00bd046e00a805f023600640bfc4892c4d046e02f806b002a460c08d81f12446006406085230a86085402981bd07624e5a02fc019003601ac0bf805f037e06ec908858725fe55d426784d9200202f4152920c837f006400d806b00be1ae49ab81f503ce02ac77f9449241a13641f6843f0099017e0bf806b0036005400c81bf00be002c244903c837f06e40ca81bf05be122400292550c1609fc6b6917b1cbe531ca2092ff052611d423d851909aa1b9a0dfd17900a606f4ad38359241906e620e95a122f105fe0358015003205fc8fd86b5037247ea0bfc06b002a00640bed171091247ea068c0d1244612248c240d1ab4210748c1406b8cae))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2cacc9142834b14cc0d24147ad8e3bf209cc18d015b188c32d80ad028e04e40b6c65502da1afc0ed416d8caa19646e581ad241904e60a380f10cb602b409c865502da47fc35f865507c6084a0b6c65523fe1aec32a935703ce05b40dd924f06364c1c0f88039071907c61c682e103e2088c02695f9082907c61688e8682db003c641827f2ece0e341cd82d5251219541cd82d107c654ea09cc659022607dc09c4147815a196c07883590d3e195432c8017028e481c9c28df309b2153497f84bd07da37442be816c828f1bec0a3865503b70e340d6c3e324ad051e0a380810719051e34f81ad0caa196435d8017028606540a389b9241241a490581f1249e0664084831b037a09340ed41478d760b240d68017028600040a381bd04da038a0d6c69f0caa1964168800f050218ac14584e12c9a529c0d682b30d910b4632a82c51ffa182474242c98d7607d4247428d828659ca110c7530519076e0b4811e837f0004003838e828f112c1228147052e4a3c13c4147a512046413f952727dd03de031809501ee048209fc2a50a7504be09f829701fe02da03ac66302120d2c03a40ad8c4601b40568143025e007449a8221028e196c32a83b52ef63bea0a3c2210286007400b865b0caa180c9059315216102b6056806c827f112c122811905d601aa056c12f0cb604fcb2e808b0502050c00e8655002e59e407180ad046a0f8a09fc935027e050c00e801701c6050c20d82210d76022c0ed831b06724c1c9af81bd060a0ae438181be827f24d40a1801d0d765c4c247412f8c4601b409f85ff0592051c0978317002e196c32c808b242247ec8008587015a5664325920c8593050c2ff84f4827f0b2424f82c9027e0d4a11fc1090d6616ac11f844b28ba239408c853301260c8c02442578212112c12b42c98d664a1403640f1828603c2162c6550cb641a215ec59f2e21050e12a8142856711041dd429f88124812043d24909d6021c22e8365086e0c04272402f8262085c236802f0c3d05f60118046828706340be81430caa196c071819b23510a5620490028523102478041438c92050a141c649014d0a0632d969684ef105c0ec426d8672111a070c1210c7203844d841f183e22392101d42d0b5a509495e92bf09bd0246048820303c24fcc14a8228847f1aec16d823e84c30dac37f8512849b0b6c3c794d0848f1924987423f869209f211dc6190d95029e22d80a727d20fe44e6850c846b161cacc40c988b6029c06493e8845f0cd42c3847f298d05e622d81788447115c9de403994ca00e210ac601290607c4a184213aa760e320fcd53b20d90246b55820323be19040c5946503c209e4183809125dd07ce19b93b9083107c631385f50c4107b61eb83d5055a084cafa41d38542190413c827b073a112c05b80d9070e024494441d1ae8604920e7c2ad25b5066e19a92cf0336076a0ddd7271efd06e608c8175036f056c08f41a985420a7a0c4c44503ed05fe137818e82fb59fc1c641738cb605ca01dc03b0a1105ce04585d682c31e1c35881610d32145c24585fd0a5d022e045801701e20e3493d808a82df11b410b804c81db001c1128153000210ac076415388ce0c02076c0b9059a02f2045c38d0116191c081408b81da0954045415182e21c520a6c6930d3212ac24540ed814a1a7c32d80ed0c964d341c640edacf203c407684770006195490391a9146241a2076c0ed01e2191c0a680ad0b0105360568655238e4ae491940ed8bfe0f14078808b01da06f491d8c8304fe560a076c3510e16078a045c18d01da196c04540ed831a03b415988d881db1bec23b80f1029a196c07686550ace46a20a6c65b2cba196c33084cf25fe03b20a3c19502260c320a1d257071904e692b8efe811704e40a1808b0caa038c25491a88287051c0a1818c828f0304327845b014e4fa499297550726000c2114143818204e432d96792cba195407191a90286481a060c50724a21fbcb76931d0562173c33e80c082870cd42c388e08283001c00e41398b960e32097c659116103c632a865b220103bea76872e81db195490540e7869a0462071c6550cb6482a068c3d50fc10336355813881975c143ed40c5a1a6030e0048014818315b4126405f8c8e017a056c587074a10ba04bc61f08da0124071804c80f70d5498286d527d9017e235850307f1014e1a183c88063121422a401d802a59d4ac68015802a07b402f401982e6437a00ac015003a006404b8f4c803f059c1ba84e68033006400e80152816441200cc01d002a1d1c00a801d02a6005400e8019003e00c402980ad00f60d8c06290e480f701ec87040ad8062014c213807b21c9014e02990e4806300c405680c106c6591a060c0c10d1a195c88e86db262a493410e857501dd02b623c8005015900c600286bb006211e4056c4c71ca100c6018971e803f005400e801f0e51007600f801500320654377801d1e8e3d04ad0848901e23d3c79f8f45015a3cd42c6939511be4c54097875e815b006416f93070692005400c8f4309123cfc0788f4505be4c1c18d8005135e076c0a0821d08e606249398118803b002c00a801d205e43cc00e80150032122486f80190912568400e801f002a02b487f80f1220e420c0cc90fc815b006416f800b0d6a007c00a827d069243fc0a6848901e243f4ad082df0d6a09f418d80051c8e) (ReplayFast.packedGroup 6 0x35409c40a58116029409c409b817a140405b402d81a6011c0f0806327864a0c1e7963a805700b405b8427013600ac12780bd0ad6074a03dc46d009100ae015802d016e112c122807b04f1026e015802d016e1aecbb3844b048a01ee1848118805700b405b83dd00561aecbb380d9025e4a22015c4270056095c236824e805700b413c8257087e0f7405e80b70ad60c5406c80472512094412e837f085a15d42398121000200ac34b402d884e0a5c14e809b00f6091408c802d04ad01ee35c8273039500b61e7809b00f6109c016862701fa02d40b4821127dd02d6313862f26062662016c07b016a00b409080d3025e508a016c3b30bf209041e7829705d600b4023409b80f602d414e82970d765dac1228575023249b412b407b853a0a5c05c807b0d7613bc122811904ae0ecc31c85a3024101ee05c842701c2026c000800300f6072c139812e81c30a5c28185d9049e013412282ea813702e414e8297084e026c070824f04cd038614e829709fa054c094822502ba072c09083490bee046404993ef04a201da04dc0b9054a026c04b8508813708fc04d814f003a02e413f863509fa518421f80e11caa0a4c89a40e1817215a42af84048137109c045809b036a0384127844b048a035414b811904ae10fc12d93ff0171096e213808b0136093c225824501aa0a5c08c80b504b64fbc0f082e104e2508c13ac62f0c4e16c41df42718136109c06a808b049e112c12282970232096c9f782e1008e098c12b81e1095a09c42ea80550b6217e434b427181a6048212dc08b049e112c12282970422046212cc1690002508a12bc04904b6013206ac08b036a093c06a8121017a174c05b856b0a1209e41848265015a04bc94185e70365035613c80b7061202f42b580d5025e4a0a127c6b90d5e072c1398349017a02dc2b585090c4a174c2ec812127b201220e5c125023e17ec2d8862f0ba6175405c804901a60084a1141b5828a0d446d3811f0bf616c42e985d5017202f4026830f053a07f408c828f287503860458265015a06d204dc08b04ca02b40c881b50d76026c05c80bd2936036c097946e8137133c27781cb01365174070812481371aec122844b049e04fc11f85a307da04a421f812f0092003404d86f502320f0c14b82d3076e03ec18c41cb89de1aec12781cb28ba168c094809508d201220e5c00709de1aec12282570395064635d8245032218ca11fc14f018508a627785ab04421d4ca2e823f039506fe05e80b9061e06fc11b92a303db0dec39a417d83a205f40f641e385ee09aa0f0c021008d062e0f081e3068608a20bec3d5079609bc156817d0315094ea9393c281f308dc05e80b907960deca1780f9022d0806236913083a7025c236937b02a64d720d1c58305ce0c2418280b6833f0a1416784dd03b50646225851106a20a5c174873482e31624b63415fabe6450a09bc15f0c8e54ec328813682bf191ca9d92cb22a5021e323808711b1053e15081d3032202dc0c9831304de0d242c18274822f049408b811e824f1b0c0934139ac5644f2091c2650271032606487e315fd0326190801515fe018614d82a30d6a094c0cf827c80bf057c091403f838619241e8825906e1004600a8649007e005400280611c1e004478e8f7f00be2a741928f7d09ba03242288f7081933e1417f92ff1ef5018602f8a9d002a00443248aff2a76002c3298f211f225834797405f80c20052008c0150022004e324928d04b208040c74011847200440d382e315fd004600a8649007e00540058011030a2bfc11c82e30f1e1a64349801302a21c540a7853e80230054324800b064a064c92894990d4a2bfca9d82e30f1e004402f8686802300441ff94b30e29017e21f801524a2017c54e800b01923e447bf8f752c323cba064c0c90ca63dc2064c65317360fb202fc0150c924a3419292850182032411c827100be068c1fa933f08ca13dc21584fd02e21e4439787150d261af433a92528193192494682590402248a02fc0150c92001419280c10192017c1e5877b064e1194ba542718472030494292e91246069c13882e3099a1af433a872a864f08e421185170d321e3c57f432595fe0c8eb3f801485fb1374a1442d98d7624d445c801505b20c8cbb3930708be2bfc17e825307460f42191c93511720c8616f8afe85b3005419082d90a810c8619088b904ca02b4b92432180660052030c64d00c1066e0cd80ac833f067c1d183d128290c7e2d5959085fb59bca0a8033033e094a172c2e52a8e0052172c8b905c3050c00b801c855f0ccc8944233aa224f0a100c64905f904ce0fd8133040107ee061823329762ff416a81e529de07ec293835c85530e6453288ef08ba027c024417f8c9a0aa4157817e84130b940f181e5041208a216ac0c30466371c3b242cb9ea23f2c8a18d5306b24514170912a8403030ca5d823329f253bc0fd85550f25059e0b382cb034a1c9416a8200862f1f64ac842c98e9a1d2c3a082c886171adc18192bd09950c1e896865322550c0e35b84cb27e24afc2124037806e23545b242ff8c92032217ec3d104b24efa17dc01701e10bce13280ac85cb0cf41a381fe85c344c48a081772e563b4c86897371cae000c2e6903885a3195c89742c983ca579421e42b3a27e0936329914a844705ec06141f189b2076e8a19449228d071e0e391308377)) (q (ReplayFast.packedGroup 6 0x8443328509275101a60348059004600740f3804928c200843b0406980b2016c01180c3005600ec08b837d00a60d6c17086310c5218d41df85750e9216bc09c842f087e012425984b1013219fc9bd94230c8a142201dc059000600ec034942f00dd01a601d81590006008c02c801d00b6030c039806901f60aac05c8097099e5224284863528c210fc231807900d501a601180c300e600ec0298059039200ac15a81191532095c12e8159000601a4094948901a602e2035c05300b600ac0354073807601be06980b680d716c40e8403b80a6008c0618059039200ac08f812106fa0d6c2ce85a7007602dc54080fb0252046412b825d00d3128434a403b824200ac08f837d00a60d6c2ce805900b60bac07d8305055602e404b803a80b3001c02c83810002008c029802b00d2047c2e4822500d6054c014842b046d01ae034812100a60004015811f0b92167402d805904fe079c037818300d501be0008635012a508c024850909420aac039807680d701a40908053000200ac08f85c90b3a08943a780230186068c02c812902c60bac188871500dd01a60008069016a01aa034c15d00b6016403482590252054c04a850900920aac25084ab00e61a5203cc01707da0362034c069004600ac02c838102c60baca248311046e133c27e806b004610fc3b380c300e301bc00b83ed038d01be06184c480d3057402d802b00b20e0402981d10b6201c4a1b40598002014c01580bd016e2a0402c8505000e4a244db83d50c8a03341ad811f01b605743344059800e000402d821900b202d43514059817a014c0158049012a01642158063044a528202cc049017a016c54085090ba6018c090402380a6016c015802300020164092812102b605542e480ed00d2083413793a9054e02dc540928b2642142403185d9009101a602c8125004604840ad8053000200ac0aa85c9068a03b402d804d27de494405a8119054e026a02cc0230002016c02c8627042e0134003816f00d10166011800100b218bc2e980072845016602c804d00464a7c049806f00f2016c2d8812915020a9c0ba81b704dd0166011929f012601e4000805b0baa192402c85b1039e536c0dc406f8046000402d86310c6a054c04a8049000e1284a11806f0a1202dc94596ec80f3008c06a85a500f2115c180407981aa166c03c8129055a2a0206ac0230012014c015812102fa01c4af440798046166c094950100462a042d7805b054e0154037809300ca018c08c9485023d01be0238023054e09bc0ad828f00ed01a605a94a32845008e10b802280bb194c32b91528047017402380232635017610b813104be011a029c053012e014c02e805b0002001c0348079024201bc3b78503284501e602e805b00a601a40e58343000e00a40a9802b02ba018c215925b046d01be037805b00d2017409085b10bee17e434c406f80ba016c03481cb03ba114a034d43f06ae01bc08f40538c6e035405c80530bb2082c026405380ba035405c805301b60d341a180b700b6082c02393ef0232511c15580690a121dbc090406b80c60122029c20b00b6035405b80530172522402e807904ea1424155818a80a7035405b80b900f2017402d800100a6072c1a680d704ea1424155811903fa01aa06bc6250ba60efa06ac05d00b6035400081e101fe1b6402980d70395035610580d481b7016c092811f0ba61eb206ac047009a511c03284ac816b18bc2ec942280f3082c0018047009a511c00384ac80bb576402e811d27450176a23811f03ba118c026405b80b616ac11093450241016e02e84f309de016c07b804900f205741d9407980ba13cc277805b01ee01240238007000200ac08f94510242090403b81dd073e172202dc05d09de13cc01582d701aa016c03c80490042026405b81290702168c472812502420744378860503ba1a6203cc05b00ba13bc05a820b05ae00ac03c837d2e9101e603c8124816b13bc09080798b460eca02dc0d5016a0b5c02e84ef09e600ac02381e1151a01e405b81290b460494090837b027a0744a23821d00b626e206ac0b501aa017206cd5cd2261035e0fe80e681ab003416b84ef00560354105821903a2168c26184c107660124bab842101ae055c08f83a30d21035e1088219041600ac1ad8119023e03ec06b80b706220f0434840d5809a0ecc2d18159024102d600a80050026019e10b83cf278501760158067037e03e405c807f01b60e3c02e820b03c1019eb2c805d817a02e4187942d0056017402381e1005a047c2b183a3079e0a3c9e180670d310176015805d042e06fa02ec0bd01720c3c02e8015030a09bc2c1828f034d017602e942d005602f41c081d10b32168c2ba80b9061e003406980db01fa047c03f812906b6043c1d18237028604e41bf8421094e1a5a02ed42d005602f41c081d10b32168c05c800100060084080804902522e04255805d051e02d408f83a30d2d02d6497869680bb0d6c08b402b84ca08fc015805d032202d409c80ad058502d602e85ab04525daa02ec05d06a2369c08f85fb2b0207940fe820700de3c641d584f102310176015823f04ca029405a8297053a0a9402e8139049e02b4122916722fa460408c84d913d2095a02ec0b5052e08fca1b846308e60124026807900ce0bac1a4811f027a01744dc40b5816e02d42318049004217c205ac23f0056) (q (ReplayFast.packedGroup 6 0x536c0c7827f056e0f2c3b8803f00c61d5c3c4868b0d12016c15d826880b30d141a7805880e71924061406f80aa01ac01a8427018651240378013239e19448e986b1045901be02a80c32892192400d819329b61ef415b91cf02ea1dc432880630292474a035c05500d63bbc010805f08de01bc06191cd0c9204c438e863b29b607040ba80731cf209fc0108fed23a21374b42823320b101be02a942d284a128ca15406b80d601bc03880c30c92008c8ff8651254e480a038c43f0186192409894db038205d403880738d561db4949817e80e30084a9683ec80df3bec3288eff00120c8a035c18700be3bf40fb880301863be431d84d91c06114477d405f8036008406181870c921c7434394db0ee20ada023c05f008e4342011d42d284a157c32480550036008c10b871d2892536c3de851301a20ada02fc0552262017c89f86b706c650b42d68139099e271c76980212892057c18588272481017e02a91310e62017c09c9671087e07c41f64065a892057a02fc73103b60154898873109b2271c76980211f96017c72b952f2281017e0108fcb0006067c81c405580ca0154061805f112a5cca034c0c321a1019644a801700aa13d202fc65b00aa030c44a805c80ab551c0a1864700a601543298657254e454a02ac053008f050c023405380aa001402f801309fa014c94a80f50b71017e02a934b0e32002437b851d09161e2c942800b077e1d4408b405b8f16069c34c83d10e9a002c02d951680ab002c32383f908ca0fdc002842300aa07040e181750c8e0fe494286f70c4e016e00481a1029a1d2c09340558c8e0fe423283f7000a4a1437b8009031e19d421192950c4e145c0b486910e9a047a029c013069e119421585a700bd00de9049069281e3ff200dc6b9250a05141aa82650036509c01b80ad002e5b4201bc01b06aa509c061802126ee09fc0a2805300360d54a1380c30042037c09c8037031249e201bc01b0c7e0d54a1380c300424edc0af814526ee09fc01b80c300a7433c88f961f1da100de061814501be04e49bb827f0d720d5421785750eb21d74a1080c51daa50840fa912280374ddc982830501be1ae41aa805b0c8a192415c80c30d360e04a8c8055022215d401b80650d0a10fc1d9801b2a220b84217813880374ddc982830505720f2c02980c30a1e0bb400d870d0e0a0004383841f0ae50196336804c806f4ddc982830500b6192434d8645057254641c083cb00a6030c287835503ee019433680372a221e1c176403785c233b430a803680cb016c32480c300aa4ddc98283050c8a0ae434d951907020f2c0a280df0d0a0414120878705da075411e869480b74ddc982830501be4fd402a869b00b6018c1c094490571018e3438681095652d202dd30506aa1ae49bb830527ea1a6c3aa83a90186495c176800326ee4c1418282eb000e02fca1782b880b30f440c74055a6ee4c1418286b906aa56243ac877127ea0ae2029c6b906aa02a410140478c924a9cb994045808a451c06f96710b5e44ac6e5815f0c9a494435593870cfa209a022c649081244ac0d49732807739b413b904a805b435432990d0805704e40569170805302b489540218056014c01d8047151a00a4010802d016e01a40f0811f0ade027c02283cd00dd0116016803b016e07840238069151a00ac0298029023e15bc04f80070b9100b6010802900762a34026804700a600ac02a85d5025217ec08f861d0ac60f3c01681e100de027a016c02b005200ec010804d00aa2a342ea812900a617ec08f80230c3a0dec15a80b90da64a82010c02900760134011805b005618bc3138a8100aa1dbc22e80450042047c01680b909fe0e1402c87e9278500b6010811f007600b45404021808a00a401d8a81008e008c029802b0c3a0dec2b182b5079e13fc9e1802101710116540804500ab00a4029802b024a0dec0e840459502016c015803b00520134023805300aa1cd403294850ac500a603180070046030c01d8a8d009a01142ea85a7025200a40b1843f0056068c03584cf0ad2030cab0807080d7008c015803b151a013402285d50b4e04a4a248063150207b411b402980c601142d3803b151a008c015800708561cd40148345046d018e01d804d087e008c06180450b5e0b8409c8575085d01160908069008a025c031406980762a340268047017a02dc54085d903c204a40ae8159013e0f749414063824200ec0228063017200b6187802c80c704941a78345024200ec02380230056018c08c82b504c601f2031c03b009a176402d83dd05564f0c28486270fd10116090803b00c6011a01dc053005600ec1e58045024a0d3c0e84045807601142fd85f70bf2047c1cf80690cea1a5a034c03b008a17ec08f831b0bea17e431386290046014c2c183cd00560124034806b016e01bc010946080df0004984406b83ce4a8c36f871500d6030c0ec823080d707640d94045808a18bc31885d30baa01a605c80490042508c0039460808b011401d83cb00d60d3c08f815b075e025c02c86ab2a0501661e683cb0046016c01582b501350116011803b079a00acaec8463286e166c2d280492eae129c0108129017202dc27f92a28077014c01580590076045c1be835b06ee01a4022807b00760164015805b00a6008c061811706fa0d6c1708069087e04e42178575077e189c31281210c0e) (ReplayFast.packedGroup 6 0x2f41d583c680e7009409c804700e644fa02ac0250272011c89f805500e72d8c0214055808e44fc0128139146642341ab941102490126023913f004a04e4039908d006200442c38042808f012403d9285008d013e29e948302d60852023c049009e011c76984a300a9011e04b8049008e3f2c89884e10149025e251815e809f0094027808101bd013e35d80492262009409c8097137240e4044908d03623b4c54793a30416010c18d804f2d51016eb63858d0035011e024805b0aea44c40238ed3014a133c99480de814b00944e3813880b7012489880471da6009406e404780920084846805b00aa13e49b28575008e5ab4868404780920154356912b008e1914ba681da80b701240128139027e016a04bc0492262012401281392e7211140008e5729b24502049ced70042423a024c65301be1acc321804907c5018e0ce8ed68093194c024912d01be1acca2286d72b19012635d81370ca6009409c80df0c86573404080892076423c0ce8ed70c2e1074abe804304160c6c2ab891b1159009601280490566128c031804906c604dc04986410492037c15e84e9015e14cc31786350d42214426484930ad20984a75809708721a3c0f294bf06ba059c0ff4097887e1012049c0490c861acc06f4063809204dc06c4025804a012602480110265012604980c2804b018c06f9257083a010c024835101c2039c01280a5211a025c1ac82091da6057c08483411f950296329908f2e5a0f8a024c04900c5009603180d9014a0092024c3fb0d6a037a012c0e101ce00940248ed31f96037c046908d06820b1c0af40498cae191c32192570d5e3f4c18b815e804b107425a8d9508ba10ec37e814b0c960394154804912fa00941f940e180c634a406f4063860e095407080eb00c60362075c0e701c21b5c05180eb0dfa0b2a075c0e70dae057c32983e3269a037a073c6fd0039038637e88d8814b109c052406380c65ba47e540dfa59604d206ed6c70271036e3c6815081af57bc05640d5ad2a02b2069d6c10159017632d805c810f021c1da40d1807a177c0f580c2802b002400a87e305be0182066c051003902fe357815e816f195ca9d9156816b004484640a98cae54ec893409f8d8e397a04dd5411fa5026632d8138812f0d642414095899e057c7e484e1285a09ac88f83352275024e0fd86490c860b2416a40438086451a048c00308a2395a03ec2550c924234890807d271644aa03ec2a12b0a064a00dc445228e006c846842d146611cc89f92cb0bb6451203dc6b32e6500c621380771f9601bc018407780de04e4010908d00d644c4ad3815e80d701dc89f83b500d604e203cd08d0036451a03bc6472a765cca035c07700d64234010801b0376161c8a3407788da191c330934b0da20d648a386872256079c105855b224101ce09c807300d644c2039c58914664f9c22084432b4e450c6a68d51097a12fcaba84d10bd23f2c406882d259614c40d5912b054a560a038c071227e0ed4b34913080e357642ba809d21a216a48a384a302be120c8908a27067244ac0328f51249a40e40b2973280df354cb99406b896a0ed4323867b027101961d0813900ca0d648a140658d7e016c89080650002395c35d812d00bd01967e580011cae1aec00393572072079c30482010099016e0af809121a2016c7a8806504fe01ac81c800311de094a035c0eb1ea2451c35d817b00d642349d1831b123501ae01081ae80cb03ac8a386bb04f6144418d908d00ca246c81c40658d7609ec19e8279073a0b4c339405b81d61aec21380011cae016c13f828b0a223f2c316805fa26217b48a0405b8002395c149914080ab057cb2c90d1008f1b5c895403f8d661182018d59902bd008e0a180ad21b50046008802305f6006e00d80472255008e01880110036571c0188011004659c42d7810d00b900c600b801102861c82008c0110b5e59c40618649007e00c4946801302ea101c1d787570ce24a52018c01101865124b3f819500160d8c02a80310166194c02cc6570fba0ee4918403180aa006c01891a720963f8c8d693af23310046039800900aa4a9c02c819500b600443f280b3010a1f7202cd2a7284a002c02c405b803600c43f64059a496150a01fc20f0382063a011c03f00b6512402a80310042017c031815f00ca50b401180590b865592032c0211f9a592432b831b0af2453a031d60b2bed017e01885750b5a51240af80dd0499016628792bd0d6e0c0c3ac403f807e00c402c805b0772019202dc03100aa573202cc0312a8e093201fc03108fa04e402a8031007e0164a24815f00b60ee4329924b2295016e3ff86d7223d0166abf8030807f0154018864502be1904ae683b90ca606748a5403180aa011c02d8063018619249259449006259c48e591f51ff247e410d8289000a126c7404031807e19d4061821703ce016c002843f00aa002c94a8009002201640188ef7275a3a02018c0312bd101660048627020a05a43a2403f8186192401f85af00b2049201fc063007e030c324924b00b6015404e805f239601c48fa40638186016cb3f806300260d3c09240638b5e1f9202dc05b00e6030c10281e7084e59fc065800b00124e1c18d81d7023e0874a5486c30d3216ec349405b8186109c035803500de111401f80132ef21e2a01fc0730186016403980c3288a0154a24801b0326)))) (q (q (ReplayFast.packedGroup 6 0x2401a805b1d4a00d400f805b1dba00fc04a809904920d8c1484099806a007c02d8edd1d860ccc050803f280a49343ba8efe80b700fc04e8094807f025400680a1003e016c04c9165000a397c00f841b22ee193c01f8fd70206032a01fc01f05125a14267803f019502660068035012a016c050809f1dde001420d8efd0c9e380c07c8ec301523acc14496850812133c04c40a99df6193c0818196813f027c04a800d005f0024017409f812a016c04d84092496475204cd42d1e01016e01a800d0142128c02d8ef723f20014740809f0b7a008404c8ff8813f016c0068095006a3bdc00f9171094647e4002938b26d6581c32081e702363fe202dc00d000a128c04a8035001a0284132801f00b63b748bb8e5f00123d5caa3809f004202647eb409f803e45ec84884e31235016e1f28095006a028404f954701560084054864108124e1c26b90030512016a055c09504ca007c2718649270d027e24786410d6e0a4201ac0352496026e32480958186003201ac095001a028400f803521be026c055841b0c9e45dc0578fd705124f1c8bc86b308c2001404f40af812a007c01a90df0142003404d80ab0c9e040c94684f722f24cfc0028107017609fc9e340ab803e45c48b2819d0d66032a04dc01f006a026c8b2800d0156001411593508157007c01a809521be028413284e3280a02f48bc409b803e00d404a90df001a099420d831f22ee138c00280b92c923f5a01ac09504ca007c01a80ab220e026c05791d5063e02d62719386815f02840068035015602548838265003e02bc2719405017a4842057d351000a10fc3da409b812a02ac3249106806b026c01a80ab801a030c0548641081102a60068047a88a030a01ac095001a0284883852b24221acc01a841b0c9e00140238461241e3a2c80184cf0f0100d601a80050199026e04a90fd017a1f9204ac2230019016e00f8e8b02565a1c801400d801a025405780a100b6003404a809b01aa035c05481131d86183c75240a981ae035408a83a11e6d026e0a1801f21be0074aee85ab01aa420a04ac65b001b016c04a800d0136033cabf80ab066a27f40fb953b0619026e04d80cf0129026e04a86492a8e102405b400d80b6003401c80de801b0034000805b0142025405a801d06c6007c04d8fc72a820abc84582490151026e1b18043066a5b64135809b09da170a05ac09d00b5003602d83a10019025600f912100b602541b18043066a02d486895411f96039e01080e180e2423205ac05b013a025602d80a11da6007c8908095066a02d48689405017a451205ac01f224227f419a809586c6451a02dc09501ea039c09c80f721a202d402d908d0c920044070405b9da603e402d913081f3193c9c540b5812a039c07b90d101ea19242049147016a351c38e40f781ea039c04a80a101ee451c251815f27c649045139145063642342d6857881ef03d40738097866a490404b40e781ea025405081430582039c07b80d5037a008496780170e22400a07bc0950519039e05082c1028603d404a92cf01ee4f145188fc121fa3b2488380e70d6e067207bc14309ae005c251910281eb025400f80eda24202be00f9688812b02bc32d80950142128c075815f0ca643546ae8d59050e060c0c0826904d60da40f482be81d7017405ec6b328890256251809501d6050c067409985125a1a04ac0a1013203ac0a1801f0ca602f4076810b012a44d43d8806e812b057c0518289012a5a12076c0ed2b9a533421484c681db194c0a1908f085e10fc9b5938b03ce57340268188817b050c3278459017903aeac6865b02be0a1c920829301d6289c19a8041037903ae00f9124817313dc91f82cd017102ae1b18042814303ac00f80f50f4a03d405580ed01d6102492580a081eb54ec055c0ed01d605ec05540ed81d6030cb1f865b01d7007c81e80eb2072050c8178017033641ba075c0c30c9241a432881f881cf434404590f281cb007c8b282f3226103862048042819f007cba240cda3aa482c74582991e0102f69258042815f007c32d9744814b007c03fc02922b501ee86782f321b9018e329806280ab4344032913103623b4a028c123003f007c01281951372155c0f386550286196c88093db2e4d007e01286550286033400f8213092a17ca00fc0250caa196c32c9209003e109c012805105c2050c32a865b0d66015403d82c501c602240de9285239e06c448d8ac11df501ee311802480ab009402881650c45007e0288025003e0154311838d02ca0b1202ac02500a20b84071802502860334024801f0caa196c1c682c507b214f485883370dae5504903807f1ff9007e012869f00aa009400f8623004a014417096df01c5015602480250426009432a865b049242c2024c69f004b095401240478c9e1ba2012c0c3004901060088042804b011c012824d0091009602a80252b1a0122012c0490082009409c82050aae26e423c865327ce423a039d2a7008501be0498fce80ab05ec0248025027201043e481bc8083004402480250272010c2c38041004a04e4a638042809301bc023913f004a04e40af80491da6023c8988055087e01cc00880430b0e4f7c9924073808e44fc84680250272057c0248ed3011e033c8984055804a04e4023913f00aa28cc8464055808e44fc0af805509ba3f2c2678073289a0d5ca1f811f0172) (q (ReplayFast.packedGroup 6 0x37cc8e14045808a410c5549024808b001c02290bd1c7656cc8604045800e06ac5549186807b001c00b8023007a194c05991e1214e417406388110a46544c8f6403d8046005c0618195004a45948cc938b214100b646391a71be646aa00dc005002f006c078801b0cb600f402a8017005a45dc0cd920e805b00b400d865b007a183403f403d8036195432d802d2352015400d80170cb600f4306920e807b01140f38055007a006c32a865b0046014402d91cf00bf372c9034051802e196c2c3805f00c201440a34061aaee490202fc65b00460d8202dc65b0c1a47e202ac05b0036195435f804f87c64d32022c01b0caa196c01191cf0036195432d802d235200f400d804522a2013a028c021241e07cc859404f8036195432d82c500064f6c7424045807a006c32a865b23ee005c07185870caa196c9ed8e852d8e3bec0108003216206ac162403d800e1bec00dc0390036008cae6801b00b60ee4023401b80363b4c010908d00e200f200dc007227e008c8988045003604e2022c007009e43440129121227e008c898804500fa010cb3f805a809f0094890802d005207bc443815f007f354c02d402d800e008c01f804f027200b4898913f007a3b4c00dc63d003500f60038077227d00b6051804f00a200f42ef81eb007e016c0128139005600b432980930f9200e2016c6b503ea00b2028c04f004a028c011802b00b61ad402a805f00a207d403d4051800e017c02a804f004a028c015805b0d6a01440fa80c480a300fc027802302be0ee4028405f804600fc027815f00a2194c02d85c52b9a00e4b0c903a80ab008c01f804f02be014401c86530272028c3e4806e80a3001c09c9131227e023c03b8ed2809f016c05182f300560424104403f80b60154027805121a200fc72b802300bd0146011804f00aa44c401f8e5700a200cc8a096c902bd0156027802301b2194c02883b90359014601c804f800e196c32a91ff0d6a190c0b986551b960f8a01fc007007e195432d91ff007e048c01f838d0d6a00042b0808d07f6000c18d854901c626e4b9182c4807f00d401f802301b200e402d9257009e194c1dc83e2809f039c769403f800200fc00e8d2900b500fe0f793570d6a016a011c023000a00fa023cd5302bd008e0038047007e4a1406180130182013c3c580230d79013e023803f0cce1f94061804f08e6145c96183d30b71013e004803e808f00fc06180c1007e002c003804f007e030c327928d01de011c1d387150f1e004c061404f807e030c1718012809b3dac7ce84591eb9011e01f86270c52108c3f780c30c9e4a34077801305c608e406d403f811600fc02d8035009a0064016864f008d013602d808b0b9600b2023c45900e500fe02d803f011612340458035008e022c00c82c70ffe057a023c047011600d2023c6b503e900fe045802102de030c22680870272030c01c87c9018601aa01cc007056500d6012973a805700ac06192990b22032a015c18d2e75008e06180050a4e002c1509288803f00cc0af4019ab8e00a2006d6fd240d001e2518007008e0bcc35d800d003e00d4015804f003204e401195d908c650dc04e804d0b3e165401f80390bc20b6c175858f0d0a092c2528689034a1c3a01cc007006a00ac02382f3003204e401c804e8033001c02382f3006a54ec323805102f600ac2138055037a013c010815f00321aec9ab81e72b9a10d4b26843f00c5015601a8007008e0bcc015800d04da010a028c035000e00ac00c86bb288a5632027c007006a00ac02382f3009e1c8400c86bb03ea11f2027c247000d01361e683d506be55f201ac03500b5011e0238019003e5d1400f8019000e00acb8240198032011e0288006803300d400c403f800e00341ff822726bd00d600386bb008d00ae16f966f00c2030a011c603000d006600386bb003e448400c90d1004607d476940238032001c0118fcb00b61bd481c90d1003e4484006914704ca019401a802105b200ac0cc908c80470064868805b000e008c769806b01ca354c8a083ad02bd00d602d83d901c1008e00c90d1003e448400386bb03e9006605e805a800f008c01f801f01da008c01f8019000e0bbc8e74007807e016c011803f014a00d4a4184cf000e02448a04007801a038c011803f014a00d40698655000e3dfa01fc0c3007e008c05e87ec8047008c01f804d01d65632011c04d003e008c02782d1009a007c011804f017a4332027c0470d661f42026c65b001a05ec0618043009a194c04b912c809b05ec06180ce8033191ca9d804d0fa200fc00c404d803200fc323953b0fd9006694286b300b5003635b92850d6e511400680f1009e003600c800d002e030c35b836302721114a0080dc8033030c00b80d8801b006400b80c3001a036200cc00d2bd643ca006c0c3009a0154006802d003e02b400c4055809a0502027c0c300590136061805b002216846a98363009e005c061815f0d6e04e402a8435260259340f3843f00c601347694063809a018a02ac0c3002e020408480550ca640ec2ed807508e60584a0482e480ab0204061813900aa40e417281cd07ce2042027c0c30022005c027800d012a44b2027c3630d6e013a04ac00d0ca6029202dc38d01bd00fe0058035801a016c01a86570136003401a80c3003e194c01f918e80b702f4061403fa496102491a4035801a) (ReplayFast.packedGroup 6 0x3fea00bc0030026003c06192590c9a0a52007c0030026003c32a8ffd002e0a1400b85f3001d005e001828d001f000c01f815f00263f2c144802522422aa484697010081000e32d80250ca6004c00b8003006a032c7ee80c3002a582c0bd91612c1e4a9c8c8934d231a137414496490e6e5662001c65b00060174023865b0ca6000c00b805d00263f3cb0595cd0bfe44b432b801c8007194c0618019002a53d400d8003001e467a001c65301860064a7a817b0006570c007c0170ca6004cb0a8a968007005c001800f0ca6004c00d801901864a9c204804b203256ac8f6401b81860064a7a80170ca6195c32d80130c9e4a9c00d8409203248cc00ed60d09ba0a243bc81e30aba1b2200dc0151fce470cb06821e8033006406180170006003c32986570026405cb0580b30ab2006c3e8803324f20bfa00dc0c30cae004c3299017002e582c059855908b24e2c91a80112185006600480c302f6005c32d80250ca6195c009801901922a847cd960b1eea3d24953804c8033006406180170ca6004c80387a12c1600548ec91b308b2193c953921c8033030c00b80030ca6195c0098019202e00547f380831fe2193c22c92a72031006623c80c3002e194c32b960b097210b421f801b0032002c83c40198186002c00c401b802e582c329960d29fe133c9a091ed24b247a200cd05d24f641ea00bc0070ca6196c01c87dd002a46ec0618025230e005c8f0864f08b24a9c9144017800e000c0098653201a196c01c87dd002a46ec061817b004a461cadc9623270e10241999229002242f2001c0070ca6000c00b80051d21005e32980170006195c74c80151ce6196c0128e650026388c061960b1cfa193c01384091d35005e00280038cb6194c72c80010cb6194c72c8025224a004c7e780392c1657346ae8d5900ba000c76b8017003a193c95380430812495c00c40038cb626e400181390ca600e425c87c90086004484740038ca6196c0098fcf0072582cae6845d000610ec058903a802f566cb0f89fd2ef60be41b3838b2c35004e00380170042004c32980c3007a008400d802d0025008600d80130ca6008c02a401b8026194c0228017032a0094011801b22d60ccc02d401b8026194c32b801b002e030c03780450056004c20580170ca6030c0bd8195004a37cc54b84cf0042090c0f980cb254e4642015c01308160fac2678007002e004c3298195004a461c010c13b0089004e0038045002e030c0bd80230056008400b80450026014402787ed018619249538d53235e5cb48d54013808a00ac00b80c302f6008c1998065000e01140d5801700560ccc00980c3270e1934005849d2c2500ae0038017008a0654012802322e64594027805922b5004e0038045002e065401280230146004c015915b22e6459402cc1ab0639004e0038045002e030c0bd8023002600868e6804f234e0e549c5401380420114009858900b2014402796c71dc901660228013002e008c02c8eef0356077a02cc0450666008400b80c302f6008c03281710089008600380450046472c8fa804f234a06ac0109064808b001c02f865100b201849018045002e030c0bd8395032a00948b98063a54e0a7a030c05f0ca2016400d801700c2030c0318071082601cc36e94f51be642ca039c06100be005c0618195004a006c02c8651008a018c03884131be60fa421f84512ce2133c03982b12dda10cc05d4073a2ee483c324840880e33a24a7a8dcb1d0d018e02c80610026006c0318e391c063a04b63858700223a2a031c05f00c2104c6f9865100c25364031805900e2354c8fc407180c2104c02c801329ca3bf4354848e80c7016403080131dfe11143f2405f80b2018400990b100be47dc00391ff1df65b1c2c380112415017e003804500b247fc00b80610186002c83485cd2412001c8ff94f500bd0166003801b002e018402280c3032a009432b865300c601bc02c90bd230e484ca66843f2ce21924204922880b3005c06180610ca6018c1dc8a9700ea01c40038061002e030c3298a9700e6016203ad21900e70ac4ac14071802e030c00d804500c2195c329806f299a10fc1dc8195004a53d48c690c12ce20f8c204923280df001c74c8e91077253d474b4063800e018c329801b00c201bc3d88e91010a3852037c0070026194c030801b1c0a020c78440638012005a030c045004601848508023002e06540129165018605ec031806585e24e1a031c011025501860228017032a00940118653214e45ac02d8335002247b202dc0c302f6570c9c3404580460114028865300ab467c00b80c3004616440594051802e030c01191990b220bd2022c01b008a013c73687ed2352001c8d3845109b259949a691aa809f001c00b80c30b22002c3fb87df002e030c2c880d1001a136400d804f0ca21144744404f87be4822022c007002e030c329802d007b03442c88058805b001c00d86530fa239cc8dd95b3009e470a009c0170016004a010c00b002d004e00d80170186004c1ea82ad2511004e00b80c30026005c01e802101860f341e7804504fe0a84324802c808b005c38e80c2807b5b94061402d800e008c00b8195004a006c01e8045005a0154554805122e5015600b80c3032a009484886dd018e204405a405183562aa481e402d800e00b2022c0070036005c0ca80250046194c02288c72376))) (q (ReplayFast.packedGroup 5 0x5c8d34025804e042c2138001001e00ac00d8039004a005c009934b1fc6138c005803a807300ac01c8017233100e6009802b004e005c92c8fe30f3246ba01bc0171fc500ae0198027828600dc013815f002a0032013c007006e050c0158027227d00ae6e5802a806f001c01584270002004c00b80f31cda11448d4402b805600dc00b91aa806f00ac8e8814302be193c00a920d000e4804007917700ae49e49074035802a0bd200dc143003500b68d38027802a009a015c013000e192421380010056029c8e6402b884e00040158007050500ae0158649254e0bd2015c42700020bfc7f684dd2a12475200cc195001e005c00c807e8003003c000818d002e02b2000c001000a04e2012c00f002e456a000c005004644c400088d88047008c0098fca8047001cb74913e8037005c89540198246003e00780250c46006432380250cb2195492b92088033001c00c86fb00490066012838d003200940a1801b009200ac0de8589004a008c25e402b802e00940468622803705dc00d40238026136c140401b8032006c0118025001e3b9420e8f01032a004c1868eb30d6a136c04495091d85008e0128013004601242228c810501008e012800f02da188a010d1a50c7a46ba00dc0072cf2009200cc06d0049003e0128195001d005e00b800f032a009406180030032032c00d80230fee03a4013940f0ef2008400691d3269611641974027800e000c3ef4021802e006400d80030046004ca9780368037003c001801b0ca24ec200dc00f00065c5200cc00f0016006c00c8021002e009c26d83e50dde003c0ca80032b5655d46408413117e103c20885c11b7e370c32e84bb0a3e210200dc0190042005c01384db000638b400d8e8705120b3a00dc0190006006c00780c30c9a10249538e8a804f001c001801b001e030c0bd839500c5008e005800e8043001c00d800f0186000c01091cd0c9e018a010c01b001e065401280c300060084011812b004e47443269386804f000c01080191cf2003c00b828909ba5a149f240238006008400b802323a20a2426e823a8047003c92c80c28043003c061864f254e003c00d8021001e001400b80031d16002c83780e90ef2597a010c4590185006e0038017001e065401280c3000645cc8ba80191cbe006c8b2864f254e45ec004801d11b245c200ed2ff279a2d8a00dc007032a0094a9791728033001400740178032001c009800f032a00940018fd7002e3fe47fd822f200500660078013000606540128fd701860044324938b1f6d005e003800f032a0094061800300263f5c00b8fed0c9e11649c5900300a63eda00bc0070026000c00b8fff1b96) (q (ReplayFast.packedGroup 4 0x23c00f40098286002400b801b005244c42ff814301bd002600b800d002200d493e801500120074010920b2412161caaf93a6803b49f4019801d241d0086004927d002a004c1978651046a4002008c0170002469400080152cad0036003800d0002469c8cc8021000e00048d291a70022425cad387d6801b001c3248001002e469c8d2833b000e00048d291a7002200748d7400580560014004c00700190016009802b00120014017806702fd00be017802b00120014098871d03865b2a017c02b002a004cb7a802f0056005409881c50a9d00be01580150e3a00bc13f803109b65a143fc4031806a00ae0038001028604e4012d13f0062161c2c480788037050c0079121002e456c00a80ca8003005c0008033004a006c0bc8328804b005c009800100663f8a00dc0070035000600380010037050c89f800d802e00b2000c01b0056003401284270002003c00b80272356456c84b84dd097a002c2ba8843007500ae00680172356372c8cc4027802600da00dc01b001b0034013802b002a483401c8013200100e600a842700023a2400791791b96474c005906d04ee1744acc402b801a050c6949144801b4b2c01586ef0016003417e87f68057004cb794027804a050c84690b3002a42d40098fb709ba002ca149022804b001c01380250066) (ReplayFast.packedGroup 3 0x18001003201a406180052ca6003c89081ef0011001600c80070002030c01280048013004c00b8fcb0052060c9ab828b017d001600080c30032001489881390002030c01140058002030c00c806a800300140008009002e3b92004c0050286000476980151dfe194477d4001800e005c006802d001a002400b80010022006c8d28ff9002a002c06891fb20ca0f7c8fc401b803600cc00e800d0036005400484450022004c7ff9003200228cc1ef8fb705ba3ea200ec63d0011006e01380118012004426d89c700110046008800d800e002400b801b0002050c09c913f0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37602 : (runProg 6 (evenMask 217) (s37602,get4 s37602 0) p37602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h78 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s37602 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3579,(R Z7263 u99 99),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1126,(R Z5110 u78 78),(R Z7779 u99 99),Z1126⟩,⟨(R u51 Z1782 51),Z5716,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2434 112),Z6720,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z359,Z3885,Z7401,Z359⟩,⟨Z1309,Z5230,Z1309,Z1309⟩,⟨(R u119 Z2006 119),(R Z6006 u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6848 u99 99),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z606,Z4875,(R (R Z7533 u99 99) u116 116),Z606⟩,⟨(R u32 Z1431 32),Z5372,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R Z6270 u116 116),Z2179,Z2179⟩,⟨Z3029,(R Z7008 u99 99),Z3029,Z3029⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5012,Z7664,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1556 96),Z5543,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,Z6490,Z2308,Z2308⟩,⟨Z3234,(R Z7142 u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3677,Z7293,(R u67 Z172 67)⟩,⟨Z1160,(R Z5136 u78 78),Z7816,Z1160⟩,⟨(R (R Z1868 u99 99) u116 116),Z5744,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u48 Z2469 48),(R Z6755 u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z405,(R Z4757 u78 78),(R Z7444 u99 99),Z405⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R u112 Z2058 112),Z6070,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2865 u55 55),Z6883,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R Z4916 u78 78),(R Z7569 u99 99),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨Z1473,Z5418,Z1473,Z1473⟩,⟨Z2203,Z6338,Z2203,Z2203⟩,⟨Z3078,(R Z7047 u116 116),Z3078,Z3078⟩⟩,⟨⟨(R u67 Z968 67),Z5041,Z7694,(R u67 Z968 67)⟩,⟨(R u96 Z1601 96),Z5611,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,Z6542,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7171,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3762,Z7336,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1206 32),(R Z5155 u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1925,Z5802,Z1925,Z1925⟩,⟨(R u113 Z2508 113),Z6794,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z512,Z4778,(R Z7476 u116 116),Z512⟩,⟨Z1374,Z5287,Z1374,Z1374⟩,⟨Z2110,Z6130,Z2110,Z2110⟩,⟨Z2958,Z6929,Z2958,Z2958⟩⟩,⟨⟨Z736,Z4945,(R (R Z7599 u99 99) u116 116),Z736⟩,⟨Z1499,Z5447,Z1499,Z1499⟩,⟨Z2238,Z6398,Z2238,Z2238⟩,⟨Z3132,Z7085,Z3132,Z3132⟩⟩,⟨⟨Z1016,(R Z5066 u78 78),Z7717,Z1016⟩,⟨(R u32 Z1637 32),Z5642,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2350 48),(R (R Z6578 u99 99) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3436,(R Z7206 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z3861,Z7360,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1245 96),(R Z5182 u78 78),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1959,Z5954,Z1959,Z1959⟩,⟨(R u51 Z2634 51),Z6821,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R u67 Z556 67),Z4816,Z7504,(R u67 Z556 67)⟩,⟨Z1402,Z5340,Z1402,Z1402⟩,⟨Z2156,Z6190,Z2156,Z2156⟩,⟨Z2989,(R Z6976 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z771,Z4984,(R Z7637 u116 116),Z771⟩,⟨Z1517,Z5472,Z1517,Z1517⟩,⟨(R u112 Z2273 112),Z6442,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7116,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R Z5083 u78 78),(R Z7748 u116 116),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1655 96),Z5674,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z6626,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,Z7238,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3616,Z7269,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u118 Z1130 118),(R Z5118 u78 78),(R (R Z7785 u99 99) u116 116),(R u118 Z1130 118)⟩,⟨Z1821,Z5723,Z1821,Z1821⟩,⟨(R u48 Z2456 48),Z6734,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z374,Z4736,Z7409,Z374⟩,⟨Z1317,Z5240,Z1317,Z1317⟩,⟨(R u119 Z2019 119),Z6034,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2821 119),(R Z6854 u99 99),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z617,(R Z4904 u78 78),Z7539,Z617⟩,⟨(R u96 Z1445 96),Z5381,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z6298,Z2183,Z2183⟩,⟨Z3037,(R Z7016 u116 116),Z3037,Z3037⟩⟩,⟨⟨Z927,Z5019,Z7670,Z927⟩,⟨(R u32 Z1573 32),Z5588,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,(R Z6499 u99 99),Z2313,Z2313⟩,⟨(R u119 Z3251 119),(R Z7146 u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3710,Z7305,(R u67 Z176 67)⟩,⟨(R u119 Z1178 119),(R Z5140 u78 78),(R Z7822 u116 116),(R u119 Z1178 119)⟩,⟨Z1873,Z5768,Z1873,Z1873⟩,⟨(R u112 Z2474 112),Z6768,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z475,(R Z4761 u78 78),Z7450,Z475⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨(R u112 Z2067 112),(R Z6078 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),Z6898,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z676,Z4924,Z7577,Z676⟩,⟨Z1477,Z5432,Z1477,Z1477⟩,⟨Z2209,Z6354,Z2209,Z2209⟩,⟨(R Z3100 u116 116),Z7054,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z989,Z5049,(R (R Z7699 u99 99) u116 116),Z989⟩,⟨(R u96 Z1605 96),Z5618,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,Z6558,Z2338,Z2338⟩,⟨Z3337,(R Z7179 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3787,Z7343,(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u32 Z1215 32),(R Z5159 u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1942,Z5810,Z1942,Z1942⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6798,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z531,Z4800,Z7487,Z531⟩,⟨Z1381,Z5298,Z1381,Z1381⟩,⟨(R (R Z2133 u73 73) u97 97),Z6142,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6950 u99 99),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z740,Z4954,(R Z7606 u116 116),Z740⟩,⟨Z1504,Z5454,Z1504,Z1504⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3141,(R Z7089 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z1036,(R Z5070 u78 78),Z7732,Z1036⟩,⟨(R u32 Z1642 32),Z5654,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6590 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,Z7217,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z334,Z3873,(R (R Z7364 u99 99) u116 116),Z334⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z5186 u78 78),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u118 Z1966 118),Z5966,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2648,Z6828,Z2648,Z2648⟩⟩,⟨⟨Z567,Z4837,Z7512,Z567⟩,⟨Z1408,Z5346,Z1408,Z1408⟩,⟨Z2162,(R Z6198 u99 99),Z2162,Z2162⟩,⟨Z2995,(R Z6986 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z775,Z4990,Z7645,Z775⟩,⟨(R u32 Z1521 32),Z5476,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z6457 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3182 u54 54),Z7121,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1096,(R Z5091 u78 78),(R Z7756 u116 116),Z1096⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5681,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),Z6643,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3530,Z7245,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3620,Z7276,Z158⟩,⟨(R u118 Z1137 118),(R Z5125 u78 78),(R Z7796 u99 99),(R u118 Z1137 118)⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨(R u48 Z2460 48),Z6740,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z379,Z4745,(R Z7425 u99 99),Z379⟩,⟨Z1330,Z5248,Z1330,Z1330⟩,⟨(R u48 Z2035 48),Z6046,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6863 u116 116),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z628,(R Z4908 u78 78),(R Z7546 u116 116),Z628⟩,⟨(R u96 Z1452 96),Z5385,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2187,(R Z6313 u99 99),Z2187,Z2187⟩,⟨(R Z3047 u115 115),(R Z7025 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5023,(R Z7677 u116 116),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1577 32),Z5597,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2318,Z6507,Z2318,Z2318⟩,⟨(R u119 Z3257 119),(R Z7152 u116 116),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨Z187,Z3733,Z7312,Z187⟩,⟨Z1186,(R Z5144 u78 78),(R Z7840 u116 116),Z1186⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5778,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2478 112),(R Z6773 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z4765 u78 78),(R (R Z7455 u99 99) u116 116),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨(R u112 Z2074 112),Z6098,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),Z6907,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z680,Z4930,(R Z7588 u99 99),Z680⟩,⟨Z1482,Z5436,Z1482,Z1482⟩,⟨Z2214,Z6362,Z2214,Z2214⟩,⟨Z3105,Z7065,Z3105,Z3105⟩⟩,⟨⟨Z993,(R Z5058 u78 78),Z7705,Z993⟩,⟨(R u32 Z1627 32),Z5624,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2342,Z6566,Z2342,Z2342⟩,⟨Z3393,Z7186,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z300,Z3828,(R Z7347 u116 116),Z300⟩,⟨(R u96 Z1229 96),(R Z5167 u78 78),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1950 u54 54),Z5852,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6804,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4804,(R Z7492 u99 99),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1388,Z5306,Z1388,Z1388⟩,⟨Z2138,Z6166,Z2138,Z2138⟩,⟨Z2978,Z6961,Z2978,Z2978⟩⟩,⟨⟨Z748,Z4960,(R Z7620 u116 116),Z748⟩,⟨Z1509,Z5460,Z1509,Z1509⟩,⟨(R u48 Z2249 48),(R Z6415 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,(R Z7098 u99 99),Z3150,Z3150⟩⟩,⟨⟨Z1042,(R Z5074 u78 78),(R Z7738 u99 99),Z1042⟩,⟨(R u96 Z1646 96),Z5663,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6597 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3458,Z7224,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3877,Z7374,(R u67 Z344 67)⟩,⟨Z1284,Z5209,Z1284,Z1284⟩,⟨Z1972,Z5983,Z1972,Z1972⟩,⟨(R u118 Z2774 118),Z6832,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z587,Z4859,Z7519,Z587⟩,⟨(R u32 Z1414 32),Z5353,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2167,Z6207,Z2167,Z2167⟩,⟨(R u51 Z3004 51),(R Z6995 u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4996,(R Z7652 u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1531 32),Z5493,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z6462,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3193 118),(R Z7128 u99 99),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1107,(R Z5095 u78 78),Z7767,Z1107⟩,⟨(R Z1759 u97 97),Z5693,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2410 48),(R Z6666 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3536,(R Z7251 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3658,(R Z7282 u116 116),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u118 Z1141 118),(R Z5129 u78 78),(R Z7805 u116 116),(R u118 Z1141 118)⟩,⟨Z1844,Z5738,Z1844,Z1844⟩,⟨(R u48 Z2465 48),Z6747,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z392,(R Z4753 u78 78),Z7437,Z392⟩,⟨Z1337,Z5258,Z1337,Z1337⟩,⟨(R u48 Z2045 48),Z6058,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6872 u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z4912 u78 78),(R Z7555 u116 116),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1463,Z5402,Z1463,Z1463⟩,⟨Z2193,Z6319,Z2193,Z2193⟩,⟨Z3052,Z7042,Z3052,Z3052⟩⟩,⟨⟨(R u51 Z945 51),Z5030,(R Z7688 u99 99),(R u51 Z945 51)⟩,⟨(R u32 Z1581 32),Z5602,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z6530,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7160 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3758,(R Z7323 u99 99),Z262⟩,⟨(R u119 Z1192 119),(R Z5148 u78 78),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5796,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2483 112),(R Z6784 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z4773,(R Z7462 u116 116),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1359,Z5280,Z1359,Z1359⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6114,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2937 113),(R Z6911 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z695,Z4937,Z7595,Z695⟩,⟨Z1486,Z5440,Z1486,Z1486⟩,⟨Z2227,Z6370,Z2227,Z2227⟩,⟨Z3121,Z7075,Z3121,Z3121⟩⟩,⟨⟨Z1004,(R Z5062 u78 78),Z7711,Z1004⟩,⟨(R u32 Z1632 32),Z5636,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2346,(R Z6571 u99 99),Z2346,Z2346⟩,⟨Z3399,Z7199,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z320,Z3832,(R Z7353 u99 99),Z320⟩,⟨(R u96 Z1238 96),(R Z5177 u78 78),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1955,Z5879,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6812 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u67 Z546 67),Z4808,Z7499,(R u67 Z546 67)⟩,⟨Z1397,Z5320,Z1397,Z1397⟩,⟨Z2144,Z6182,Z2144,Z2144⟩,⟨Z2985,Z6969,Z2985,Z2985⟩⟩,⟨⟨Z763,Z4979,Z7633,Z763⟩,⟨Z1513,Z5467,Z1513,Z1513⟩,⟨(R u48 Z2259 48),(R Z6425 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),Z7110,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z5079 u78 78),(R Z7742 u116 116),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1650 96),Z5670,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6602,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3464,Z7230,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z353,Z3881,(R Z7386 u116 116),Z353⟩,⟨(R (R Z1304 u73 73) u81 81),Z5217,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1990,Z5997,Z1990,Z1990⟩,⟨(R u118 Z2778 118),(R Z6839 u99 99),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z593,Z4868,Z7528,Z593⟩,⟨(R u32 Z1424 32),Z5362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2172,Z6226,Z2172,Z2172⟩,⟨(R u51 Z3016 51),(R Z7002 u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5005,(R Z7658 u99 99),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1535 32),Z5502,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,(R Z6470 u116 116),Z2304,Z2304⟩,⟨(R u118 Z3204 118),Z7136,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z1121 u54 54),(R Z5101 u78 78),(R Z7773 u99 99),(R Z1121 u54 54)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5710,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),Z6701,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3566,(R Z7257 u99 99),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3596,(R Z7264 u99 99),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1127,(R Z5115 u78 78),(R Z7780 u99 99),Z1127⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5718,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2435 112),(R Z6722 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z365,Z3886,(R Z7402 u99 99),Z365⟩,⟨Z1312,Z5235,Z1312,Z1312⟩,⟨Z2007,Z6022,Z2007,Z2007⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6849 u99 99),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z612,Z4883,(R Z7536 u99 99),Z612⟩,⟨(R u32 Z1432 32),Z5375,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,(R Z6272 u116 116),Z2180,Z2180⟩,⟨Z3031,(R Z7010 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5014,Z7665,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1558 96),Z5552,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2309,Z6494,Z2309,Z2309⟩,⟨(R Z3235 u55 55),(R Z7143 u99 99),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3679,(R Z7298 u99 99),(R u67 Z173 67)⟩,⟨Z1162,(R Z5137 u78 78),Z7817,Z1162⟩,⟨(R (R Z1869 u99 99) u116 116),Z5745,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u48 Z2471 48),(R Z6758 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z459,(R Z4758 u78 78),Z7445,Z459⟩,⟨Z1342,Z5263,Z1342,Z1342⟩,⟨(R u112 Z2061 112),Z6074,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2866 u54 54),Z6891,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4918 u78 78),Z7571,(R (R Z668 u69 69) u78 78)⟩,⟨Z1474,Z5422,Z1474,Z1474⟩,⟨Z2204,Z6342,Z2204,Z2204⟩,⟨Z3081,Z7050,Z3081,Z3081⟩⟩,⟨⟨(R u67 Z970 67),Z5042,Z7695,(R u67 Z970 67)⟩,⟨(R u96 Z1602 96),Z5612,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2334,Z6543,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7172,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3763,(R Z7337 u116 116),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),(R Z5156 u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1929,Z5805,Z1929,Z1929⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6795,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨Z518,Z4779,(R Z7477 u116 116),Z518⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨Z2115,(R Z6133 u99 99),Z2115,Z2115⟩,⟨Z2959,(R Z6937 u99 99),Z2959,Z2959⟩⟩,⟨⟨Z737,Z4946,(R Z7602 u99 99),Z737⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨(R Z2239 u99 99),Z6401,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3134,(R Z7086 u99 99),Z3134,Z3134⟩⟩,⟨⟨Z1017,(R Z5067 u78 78),(R Z7720 u116 116),Z1017⟩,⟨(R u32 Z1638 32),Z5646,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),(R (R Z6579 u99 99) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3437,Z7208,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3862,Z7361,(R u67 Z331 67)⟩,⟨(R u96 Z1247 96),(R Z5183 u78 78),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u118 Z1960 118),Z5958,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2645,Z6822,Z2645,Z2645⟩⟩,⟨⟨Z557,Z4817,(R Z7506 u116 116),Z557⟩,⟨Z1404,Z5342,Z1404,Z1404⟩,⟨Z2157,Z6193,Z2157,Z2157⟩,⟨Z2991,Z6982,Z2991,Z2991⟩⟩,⟨⟨Z772,Z4985,Z7642,Z772⟩,⟨Z1518,Z5473,Z1518,Z1518⟩,⟨(R u112 Z2274 112),Z6446,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3179 u54 54),Z7117,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R Z5087 u78 78),Z7751,(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1658 96),Z5675,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6630 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3514,(R Z7239 u99 99),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3617,Z7270,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u118 Z1131 118),(R Z5120 u78 78),(R (R Z7786 u99 99) u116 116),(R u118 Z1131 118)⟩,⟨Z1822,Z5724,Z1822,Z1822⟩,⟨(R u48 Z2457 48),Z6736,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z375,Z4742,Z7411,Z375⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨(R Z2025 u99 99),Z6035,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 Z2822 119),(R Z6855 u99 99),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z618,(R Z4905 u78 78),(R Z7540 u116 116),Z618⟩,⟨(R u96 Z1446 96),Z5382,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2184,Z6302,Z2184,Z2184⟩,⟨Z3038,Z7019,Z3038,Z3038⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5020,Z7672,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1574 32),Z5589,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,(R Z6500 u99 99),Z2314,Z2314⟩,⟨(R u119 Z3252 119),Z7149,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z184,Z3715,Z7306,Z184⟩,⟨(R u119 Z1181 119),(R Z5141 u78 78),Z7830,(R u119 Z1181 119)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z5772,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u112 Z2475 112),Z6769,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z478,(R Z4762 u78 78),Z7452,Z478⟩,⟨Z1349,Z5267,Z1349,Z1349⟩,⟨(R u112 Z2070 112),(R Z6079 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z6899,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z677,Z4926,(R Z7579 u99 99),Z677⟩,⟨Z1478,Z5433,Z1478,Z1478⟩,⟨Z2210,Z6357,Z2210,Z2210⟩,⟨Z3101,Z7056,Z3101,Z3101⟩⟩,⟨⟨Z990,Z5050,(R Z7702 u99 99),Z990⟩,⟨(R u96 Z1606 96),Z5619,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2339,Z6561,Z2339,Z2339⟩,⟨Z3339,Z7181,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3789,(R Z7344 u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1218 32),(R Z5160 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1945 u54 54),Z5816,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2556 113),Z6799,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4801,Z7488,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6146 u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6952,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z741,Z4956,(R Z7612 u116 116),Z741⟩,⟨Z1505,Z5455,Z1505,Z1505⟩,⟨(R u48 Z2243 48),Z6410,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3143,Z7092,Z3143,Z3143⟩⟩,⟨⟨(R Z1037 u116 116),(R Z5071 u78 78),(R Z7733 u99 99),(R Z1037 u116 116)⟩,⟨(R u96 Z1643 96),Z5656,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z6591 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,(R Z7218 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z335,Z3874,(R Z7367 u99 99),Z335⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5192 u78 78),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u118 Z1967 118),Z5970,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2771 118),Z6829,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z568,Z4839,(R Z7513 u99 99),Z568⟩,⟨Z1409,Z5347,Z1409,Z1409⟩,⟨Z2164,Z6202,Z2164,Z2164⟩,⟨Z2997,Z6989,Z2997,Z2997⟩⟩,⟨⟨Z777,Z4991,(R Z7646 u116 116),Z777⟩,⟨(R u32 Z1522 32),Z5480,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6458 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u54 54),(R Z7122 u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1098,(R Z5092 u78 78),(R Z7757 u116 116),Z1098⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5687,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),Z6646,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3531,Z7246,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3653,Z7277,Z159⟩,⟨Z1138,(R Z5126 u78 78),(R Z7797 u116 116),Z1138⟩,⟨Z1834,Z5733,Z1834,Z1834⟩,⟨(R u48 Z2461 48),Z6741,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z382,Z4750,(R Z7428 u116 116),Z382⟩,⟨Z1333,Z5249,Z1333,Z1333⟩,⟨(R u48 Z2038 48),Z6048,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6866,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z634,(R Z4909 u78 78),Z7549,Z634⟩,⟨(R u96 Z1456 96),Z5389,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2188,(R Z6314 u99 99),Z2188,Z2188⟩,⟨(R Z3049 u115 115),(R Z7026 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5024,Z7685,(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1578 32),Z5598,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,(R Z6510 u116 116),Z2319,Z2319⟩,⟨Z3260,Z7155,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3735,(R Z7314 u116 116),(R Z193 u66 66)⟩,⟨(R u119 Z1187 119),(R Z5145 u78 78),(R Z7841 u116 116),(R u119 Z1187 119)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6776,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z4767 u78 78),(R Z7458 u99 99),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1354,Z5277,Z1354,Z1354⟩,⟨(R u112 Z2076 112),Z6102,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),(R Z6908 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z692,Z4931,Z7590,Z692⟩,⟨Z1483,Z5437,Z1483,Z1483⟩,⟨Z2218,(R Z6365 u99 99),Z2218,Z2218⟩,⟨Z3108,Z7066,Z3108,Z3108⟩⟩,⟨⟨Z999,(R Z5059 u78 78),(R Z7706 u116 116),Z999⟩,⟨(R u32 Z1628 32),Z5625,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2343,Z6567,Z2343,Z2343⟩,⟨Z3394,Z7187,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z308,Z3829,Z7350,Z308⟩,⟨(R u96 Z1232 96),(R Z5172 u78 78),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6805,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R u67 Z543 67),Z4805,Z7494,(R u67 Z543 67)⟩,⟨Z1389,Z5314,Z1389,Z1389⟩,⟨Z2140,Z6174,Z2140,Z2140⟩,⟨Z2982,(R Z6962 u99 99),Z2982,Z2982⟩⟩,⟨⟨Z749,Z4961,(R Z7621 u116 116),Z749⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R u48 Z2253 48),(R Z6416 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3152 u117 117),(R Z7101 u116 116),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1044,(R Z5075 u78 78),(R Z7739 u99 99),Z1044⟩,⟨(R u96 Z1647 96),Z5665,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6598 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z7225,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3878,Z7375,(R u67 Z345 67)⟩,⟨Z1287,Z5211,Z1287,Z1287⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u118 Z2775 118),(R Z6833 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z588,Z4860,(R Z7522 u99 99),Z588⟩,⟨(R u32 Z1418 32),Z5354,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2169,(R Z6210 u116 116),Z2169,Z2169⟩,⟨Z3005,Z6998,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4997,(R Z7653 u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1532 32),Z5494,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,Z6466,Z2292,Z2292⟩,⟨Z3194,Z7130,Z3194,Z3194⟩⟩,⟨⟨Z1112,(R Z5096 u78 78),Z7768,Z1112⟩,⟨(R (R Z1760 u66 66) u97 97),Z5697,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),(R Z6668 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3540,Z7254,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3660,Z7290,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1142,(R Z5131 u78 78),(R Z7806 u116 116),Z1142⟩,⟨(R (R Z1865 u99 99) u116 116),Z5741,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u48 Z2466 48),Z6748,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z395,(R Z4754 u78 78),(R Z7438 u116 116),Z395⟩,⟨Z1338,Z5259,Z1338,Z1338⟩,⟨(R u48 Z2047 48),Z6062,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,(R Z6873 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z4913 u78 78),(R Z7556 u116 116),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1466,Z5403,Z1466,Z1466⟩,⟨Z2199,Z6322,Z2199,Z2199⟩,⟨Z3054,Z7043,Z3054,Z3054⟩⟩,⟨⟨(R u51 Z954 51),Z5036,Z7689,(R u51 Z954 51)⟩,⟨(R u32 Z1582 32),Z5603,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R Z6534 u99 99),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7161 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3759,(R Z7326 u116 116),Z263⟩,⟨(R u119 Z1193 119),(R Z5150 u78 78),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5797,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2484 112),(R Z6787 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4774,Z7466,(R (R Z509 u66 66) u73 73)⟩,⟨Z1360,Z5282,Z1360,Z1360⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6118,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2939 113),Z6916,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z697,Z4939,Z7596,Z697⟩,⟨Z1489,Z5442,Z1489,Z1489⟩,⟨Z2228,Z6373,Z2228,Z2228⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7076 u116 116),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1005,(R Z5063 u78 78),(R Z7712 u116 116),Z1005⟩,⟨(R u32 Z1633 32),Z5637,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2347,(R Z6574 u99 99),Z2347,Z2347⟩,⟨Z3432,Z7200,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z3858,Z7355,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1241 96),(R Z5178 u78 78),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u118 Z1956 118),(R Z5919 u99 99),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6818,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u67 Z547 67),Z4809,Z7501,(R u67 Z547 67)⟩,⟨Z1399,Z5321,Z1399,Z1399⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨Z2986,Z6972,Z2986,Z2986⟩⟩,⟨⟨Z764,Z4980,(R Z7634 u99 99),Z764⟩,⟨Z1514,Z5468,Z1514,Z1514⟩,⟨(R u48 Z2260 48),(R Z6426 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),Z7111,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z5080 u78 78),Z7745,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1651 96),Z5671,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),(R Z6606 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,Z7231,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z354,Z3882,(R Z7387 u116 116),Z354⟩,⟨(R (R Z1305 u73 73) u81 81),Z5224,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1992,Z5998,Z1992,Z1992⟩,⟨(R u118 Z2779 118),Z6840,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z594,Z4869,Z7529,Z594⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z6230,Z2176,Z2176⟩,⟨Z3018,(R (R Z7003 u99 99) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z883,Z5006,(R Z7659 u99 99),Z883⟩,⟨(R u96 Z1546 96),Z5503,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R Z6472 u116 116),Z2305,Z2305⟩,⟨Z3207,(R Z7137 u99 99),Z3207,Z3207⟩⟩,⟨⟨Z1122,(R Z5104 u78 78),(R Z7774 u99 99),Z1122⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z6710,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3569,(R Z7258 u99 99),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3614,Z7265,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u118 Z1128 118),(R Z5116 u78 78),(R Z7781 u99 99),(R u118 Z1128 118)⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R Z6725 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z366,(R Z4733 u78 78),Z7404,Z366⟩,⟨Z1315,Z5236,Z1315,Z1315⟩,⟨(R u119 Z2017 119),Z6029,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6850 u99 99) u116 116),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z614,Z4887,(R Z7537 u99 99),Z614⟩,⟨(R u96 Z1440 96),Z5376,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2181,Z6286,Z2181,Z2181⟩,⟨Z3032,Z7013,Z3032,Z3032⟩⟩,⟨⟨Z920,Z5015,Z7666,Z920⟩,⟨(R u96 Z1560 96),Z5554,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,(R Z6497 u99 99),Z2310,Z2310⟩,⟨(R Z3236 u55 55),(R Z7144 u99 99),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3680,(R Z7301 u116 116),(R u67 Z174 67)⟩,⟨(R Z1173 u55 55),(R Z5138 u78 78),(R Z7820 u116 116),(R Z1173 u55 55)⟩,⟨(R Z1870 u116 116),Z5746,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2472 112),Z6761,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z471,(R Z4759 u78 78),Z7446,Z471⟩,⟨Z1343,Z5264,Z1343,Z1343⟩,⟨(R u112 Z2064 112),Z6076,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6892 u99 99),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R Z4919 u78 78),(R Z7572 u116 116),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨Z1475,Z5423,Z1475,Z1475⟩,⟨Z2205,Z6346,Z2205,Z2205⟩,⟨Z3088,Z7051,Z3088,Z3088⟩⟩,⟨⟨(R u67 Z979 67),Z5045,(R Z7697 u99 99),(R u67 Z979 67)⟩,⟨(R u96 Z1603 96),Z5615,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2336,(R Z6546 u116 116),Z2336,Z2336⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z289,Z3764,Z7340,Z289⟩,⟨(R u32 Z1210 32),(R Z5157 u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6796,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z519,Z4790,(R Z7478 u116 116),Z519⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨(R Z2130 u97 97),(R Z6134 u99 99),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2965,(R Z6940 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z738,Z4951,(R Z7603 u99 99),Z738⟩,⟨Z1502,Z5449,Z1502,Z1502⟩,⟨(R Z2240 u99 99),Z6402,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3137,Z7087,Z3137,Z3137⟩⟩,⟨⟨Z1018,(R Z5068 u78 78),(R Z7721 u116 116),Z1018⟩,⟨(R u32 Z1639 32),Z5652,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),(R (R Z6580 u99 99) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3439,Z7212,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3863,(R Z7362 u99 99),(R u67 Z332 67)⟩,⟨Z1254,(R Z5184 u78 78),Z1254,Z1254⟩,⟨(R u118 Z1962 118),Z5962,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2646,(R Z6823 u116 116),Z2646,Z2646⟩⟩,⟨⟨(R Z561 u73 73),Z4818,Z7510,(R Z561 u73 73)⟩,⟨Z1406,Z5343,Z1406,Z1406⟩,⟨Z2158,Z6194,Z2158,Z2158⟩,⟨Z2992,(R Z6983 u99 99),Z2992,Z2992⟩⟩,⟨⟨Z773,Z4986,(R Z7643 u99 99),Z773⟩,⟨Z1519,Z5474,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z6450,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3180 u54 54),Z7118,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R Z5089 u78 78),Z7752,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z6641,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,Z7241,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3618,(R Z7272 u116 116),(R (R u67 Z139 67) u99 99)⟩,⟨Z1133,(R Z5121 u78 78),(R Z7794 u99 99),Z1133⟩,⟨Z1828,Z5725,Z1828,Z1828⟩,⟨(R u48 Z2458 48),Z6737,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z377,Z4743,(R Z7414 u99 99),Z377⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨(R u119 Z2823 119),Z6860,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z621,(R Z4906 u78 78),Z7544,Z621⟩,⟨(R u96 Z1450 96),Z5383,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2185,Z6306,Z2185,Z2185⟩,⟨Z3044,Z7020,Z3044,Z3044⟩⟩,⟨⟨(R Z931 u81 81),Z5021,(R Z7675 u116 116),(R Z931 u81 81)⟩,⟨(R u32 Z1575 32),Z5591,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z6502,Z2315,Z2315⟩,⟨(R u119 Z3254 119),Z7150,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z185,Z3716,Z7310,Z185⟩,⟨(R u119 Z1184 119),(R Z5142 u78 78),Z7831,(R u119 Z1184 119)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5773,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2476 112),(R Z6770 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z4763 u78 78),(R Z7453 u99 99),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1350,Z5269,Z1350,Z1350⟩,⟨(R u112 Z2071 112),Z6090,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),Z6900,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z678,Z4928,(R Z7582 u116 116),Z678⟩,⟨Z1479,Z5434,Z1479,Z1479⟩,⟨Z2211,Z6358,Z2211,Z2211⟩,⟨(R Z3103 u116 116),(R Z7059 u99 99),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z991,Z5056,(R Z7703 u99 99),Z991⟩,⟨(R u96 Z1607 96),Z5620,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2340,Z6562,Z2340,Z2340⟩,⟨Z3341,(R Z7182 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3791,Z7345,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u32 Z1219 32),(R Z5163 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1946,Z5841,Z1946,Z1946⟩,⟨(R u113 Z2557 113),(R Z6800 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4802,Z7490,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1383,Z5304,Z1383,Z1383⟩,⟨(R (R Z2135 u73 73) u97 97),Z6158,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2973,(R Z6953 u116 116),Z2973,Z2973⟩⟩,⟨⟨Z742,Z4957,Z7615,Z742⟩,⟨Z1506,Z5458,Z1506,Z1506⟩,⟨(R u48 Z2247 48),(R Z6413 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3144,Z7093,Z3144,Z3144⟩⟩,⟨⟨(R Z1040 u116 116),(R Z5072 u78 78),(R Z7734 u99 99),(R Z1040 u116 116)⟩,⟨(R u96 Z1644 96),Z5657,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z6594 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3455,Z7220,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z336,Z3875,(R Z7368 u99 99),Z336⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5203,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u118 Z1969 118),Z5974,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2772 118),(R Z6830 u99 99),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z569,Z4840,Z7515,Z569⟩,⟨Z1411,Z5351,Z1411,Z1411⟩,⟨Z2165,Z6205,Z2165,Z2165⟩,⟨Z2998,Z6990,Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4993,Z7649,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1523 32),Z5483,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6459 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3189 118),Z7125,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1100,(R Z5093 u78 78),(R Z7758 u116 116),Z1100⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5691,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),Z6650,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3533,(R Z7248 u99 99),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3654,(R Z7280 u116 116),Z160⟩,⟨(R u118 Z1139 118),(R Z5127 u78 78),Z7800,(R u118 Z1139 118)⟩,⟨Z1840,Z5736,Z1840,Z1840⟩,⟨(R u48 Z2462 48),(R Z6742 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z383,(R Z4751 u78 78),Z7432,Z383⟩,⟨Z1335,Z5251,Z1335,Z1335⟩,⟨(R u48 Z2039 48),Z6050,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6867,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z4910 u78 78),Z7550,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1457 96),Z5397,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,(R Z6315 u99 99),Z2189,Z2189⟩,⟨(R Z3050 u115 115),Z7036,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z936,Z5027,Z7686,Z936⟩,⟨(R u32 Z1579 32),Z5599,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,(R Z6512 u116 116),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7156,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3739,Z7318,Z247⟩,⟨(R u119 Z1189 119),(R Z5146 u78 78),(R Z7842 u116 116),(R u119 Z1189 119)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5782,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2481 112),Z6779,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z501,Z4769,(R Z7459 u99 99),Z501⟩,⟨Z1355,Z5278,Z1355,Z1355⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6909,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z693,Z4932,(R Z7591 u116 116),Z693⟩,⟨Z1484,Z5438,Z1484,Z1484⟩,⟨Z2219,(R Z6366 u99 99),Z2219,Z2219⟩,⟨Z3109,Z7068,Z3109,Z3109⟩⟩,⟨⟨Z1002,(R Z5060 u78 78),Z7709,Z1002⟩,⟨(R u32 Z1629 32),Z5632,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2344,(R Z6569 u99 99),Z2344,Z2344⟩,⟨Z3395,Z7188,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z309,Z3830,Z7351,Z309⟩,⟨(R u96 Z1235 96),(R Z5173 u78 78),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u118 Z1953 118),Z5862,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6808,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z544,Z4806,(R Z7495 u116 116),Z544⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨Z2141,Z6175,Z2141,Z2141⟩,⟨Z2983,Z6964,Z2983,Z2983⟩⟩,⟨⟨Z761,Z4965,(R Z7622 u116 116),Z761⟩,⟨Z1511,Z5464,Z1511,Z1511⟩,⟨(R u48 Z2254 48),Z6418,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),Z7108,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z5077 u78 78),(R Z7740 u99 99),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u96 Z1648 96),Z5666,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z6599 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,Z7228,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z346,Z3879,(R Z7377 u116 116),Z346⟩,⟨(R (R Z1301 u73 73) u81 81),Z5213,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1981,Z5990,Z1981,Z1981⟩,⟨(R u118 Z2776 118),Z6836,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z590,Z4861,Z7524,Z590⟩,⟨(R u32 Z1419 32),Z5356,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z6221,Z2170,Z2170⟩,⟨Z3006,Z6999,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5001,(R (R Z7654 u99 99) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1533 32),Z5498,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z6467,Z2295,Z2295⟩,⟨(R u118 Z3202 118),(R Z7131 u116 116),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z1117 u54 54),(R Z5097 u78 78),(R Z7769 u99 99),(R Z1117 u54 54)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5701,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6670 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3543,Z7255,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3672,Z7291,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1148,(R Z5132 u78 78),(R Z7807 u116 116),Z1148⟩,⟨(R Z1866 u99 99),Z5742,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2467 48),Z6750,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z403,(R Z4755 u78 78),Z7442,Z403⟩,⟨Z1339,Z5260,Z1339,Z1339⟩,⟨(R u48 Z2048 48),Z6063,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2861 u54 54) u55 55),Z6881,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z660,(R Z4914 u78 78),Z7566,Z660⟩,⟨Z1471,Z5407,Z1471,Z1471⟩,⟨Z2201,Z6324,Z2201,Z2201⟩,⟨Z3075,(R Z7044 u99 99),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5037,Z7690,(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1599 96),Z5607,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2331,Z6538,Z2331,Z2331⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7162 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3760,(R Z7334 u99 99),Z267⟩,⟨Z1195,(R Z5151 u78 78),Z1195,Z1195⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5800,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2485 112),Z6790,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z4775,(R Z7468 u116 116),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6122,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2942,(R Z6923 u99 99),Z2942,Z2942⟩⟩,⟨⟨Z724,Z4940,(R Z7597 u99 99),Z724⟩,⟨Z1497,Z5444,Z1497,Z1497⟩,⟨Z2231,Z6374,Z2231,Z2231⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7080,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1014,(R Z5064 u78 78),Z7715,Z1014⟩,⟨(R u32 Z1634 32),Z5638,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2348,(R Z6575 u99 99),Z2348,Z2348⟩,⟨Z3433,Z7202,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z3859,(R Z7356 u116 116),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1242 96),(R Z5180 u78 78),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1957,Z5923,Z1957,Z1957⟩,⟨(R (R u51 Z2600 51) u55 55),Z6819,(R (R u51 Z2600 51) u55 55),(R (R u51 Z2600 51) u55 55)⟩⟩,⟨⟨Z548,Z4810,Z7502,Z548⟩,⟨Z1400,Z5326,Z1400,Z1400⟩,⟨Z2146,Z6186,Z2146,Z2146⟩,⟨Z2987,(R Z6973 u99 99),Z2987,Z2987⟩⟩,⟨⟨Z765,Z4981,Z7635,Z765⟩,⟨Z1515,Z5469,Z1515,Z1515⟩,⟨(R u48 Z2261 48),(R Z6427 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7112 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z1070,(R Z5081 u78 78),Z7746,Z1070⟩,⟨(R u96 Z1652 96),Z5672,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z6618,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3467,(R Z7232 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z356,Z3883,Z7395,Z356⟩,⟨(R (R Z1306 u73 73) u81 81),Z5225,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1999,Z5999,Z1999,Z1999⟩,⟨(R u118 Z2780 118),(R Z6842 u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z595,Z4870,(R Z7531 u99 99),Z595⟩,⟨(R u32 Z1426 32),Z5367,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,Z6254,Z2177,Z2177⟩,⟨Z3026,(R Z7006 u99 99),Z3026,Z3026⟩⟩,⟨⟨Z894,Z5007,Z7660,Z894⟩,⟨(R u96 Z1547 96),Z5535,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,Z6482,Z2306,Z2306⟩,⟨Z3211,(R Z7138 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z1124,(R Z5106 u78 78),(R Z7775 u99 99),Z1124⟩,⟨(R u51 Z1771 51),Z5712,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2432 112),Z6714,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R (R Z7259 u99 99) u116 116),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3615,(R Z7266 u116 116),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1129,(R Z5117 u78 78),(R (R Z7784 u99 99) u116 116),Z1129⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u112 Z2437 112),Z6728,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z372,Z4734,(R Z7405 u116 116),Z372⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨Z2018,Z6030,Z2018,Z2018⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6853 u99 99),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z616,Z4888,(R Z7538 u99 99),Z616⟩,⟨(R u96 Z1444 96),Z5377,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2182,Z6294,Z2182,Z2182⟩,⟨Z3035,Z7014,Z3035,Z3035⟩⟩,⟨⟨Z922,Z5016,(R Z7667 u116 116),Z922⟩,⟨Z1572,Z5587,Z1572,Z1572⟩,⟨Z2312,(R Z6498 u99 99),Z2312,Z2312⟩,⟨(R u119 Z3248 119),Z7145,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3708,Z7304,(R u67 Z175 67)⟩,⟨Z1175,(R Z5139 u78 78),(R Z7821 u116 116),Z1175⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u112 Z2473 112),Z6767,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z472,(R Z4760 u78 78),(R Z7447 u116 116),Z472⟩,⟨Z1347,Z5265,Z1347,Z1347⟩,⟨(R u112 Z2065 112),(R Z6077 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6895 u116 116),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z4920 u78 78),Z7576,(R (R Z670 u69 69) u73 73)⟩,⟨Z1476,Z5431,Z1476,Z1476⟩,⟨Z2206,Z6350,Z2206,Z2206⟩,⟨(R Z3099 u116 116),Z7053,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5046,(R Z7698 u99 99),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1604 96),Z5616,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2337,Z6557,Z2337,Z2337⟩,⟨Z3335,Z7178,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3784,Z7341,(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R u32 Z1212 32),(R Z5158 u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6797 u99 99),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z522,Z4799,Z7486,Z522⟩,⟨Z1380,Z5296,Z1380,Z1380⟩,⟨(R (R Z2131 u73 73) u97 97),Z6138,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6943,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z739,Z4953,(R Z7604 u99 99),Z739⟩,⟨Z1503,Z5453,Z1503,Z1503⟩,⟨(R Z2241 u99 99),Z6404,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3138,Z7088,Z3138,Z3138⟩⟩,⟨⟨Z1027,(R Z5069 u78 78),(R Z7722 u116 116),Z1027⟩,⟨(R u32 Z1640 32),Z5653,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),(R Z6589 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3451,Z7215,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3864,(R Z7363 u99 99),(R u67 Z333 67)⟩,⟨Z1255,(R Z5185 u78 78),Z1255,Z1255⟩,⟨Z1963,Z5963,Z1963,Z1963⟩,⟨Z2647,Z6826,Z2647,Z2647⟩⟩,⟨⟨Z565,Z4828,Z7511,Z565⟩,⟨Z1407,Z5345,Z1407,Z1407⟩,⟨Z2159,Z6195,Z2159,Z2159⟩,⟨Z2994,Z6985,Z2994,Z2994⟩⟩,⟨⟨Z774,Z4989,Z7644,Z774⟩,⟨(R u32 Z1520 32),Z5475,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z6454,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R Z7119 u99 99),Z3181,Z3181⟩⟩,⟨⟨Z1095,(R Z5090 u78 78),Z7753,Z1095⟩,⟨Z1723,Z5679,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z6642,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,(R Z7242 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3619,Z7275,Z141⟩,⟨(R u118 Z1134 118),(R Z5122 u78 78),(R Z7795 u99 99),(R u118 Z1134 118)⟩,⟨Z1831,Z5727,Z1831,Z1831⟩,⟨(R u48 Z2459 48),(R Z6739 u99 99),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z378,Z4744,(R Z7417 u116 116),Z378⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨(R u48 Z2032 48),Z6042,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2833 119),Z6861,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z622,(R Z4907 u78 78),Z7545,Z622⟩,⟨(R u96 Z1451 96),Z5384,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2186,Z6310,Z2186,Z2186⟩,⟨(R Z3046 u115 115),(R Z7024 u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5022,(R Z7676 u116 116),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1576 32),Z5592,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2317,Z6506,Z2317,Z2317⟩,⟨(R u119 Z3255 119),Z7151,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z186,Z3719,(R Z7311 u99 99),Z186⟩,⟨Z1185,(R Z5143 u78 78),Z7832,Z1185⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5777,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2477 112),Z6772,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R Z4764 u78 78),(R Z7454 u99 99),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1351,Z5271,Z1351,Z1351⟩,⟨(R u112 Z2073 112),Z6094,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2928 113),Z6902,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z679,Z4929,Z7586,Z679⟩,⟨Z1480,Z5435,Z1480,Z1480⟩,⟨Z2212,Z6359,Z2212,Z2212⟩,⟨(R Z3104 u116 116),(R Z7062 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z992,(R Z5057 u78 78),(R Z7704 u99 99),Z992⟩,⟨(R u96 Z1608 96),Z5623,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2341,Z6565,Z2341,Z2341⟩,⟨Z3392,Z7185,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z3826,Z7346,(R (R Z299 u66 66) u78 78)⟩,⟨(R u32 Z1221 32),(R Z5164 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1948 u54 54),Z5842,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4803,Z7491,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1385,Z5305,Z1385,Z1385⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z2975,Z6960,Z2975,Z2975⟩⟩,⟨⟨Z747,Z4959,Z7616,Z747⟩,⟨Z1508,Z5459,Z1508,Z1508⟩,⟨(R u48 Z2248 48),(R Z6414 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z7094,Z3147,Z3147⟩⟩,⟨⟨(R Z1041 u116 116),(R Z5073 u78 78),(R (R Z7735 u99 99) u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1645 96),Z5658,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R Z6596 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,(R Z7221 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3876,(R Z7369 u99 99),(R u67 Z343 67)⟩,⟨Z1281,Z5208,Z1281,Z1281⟩,⟨(R u118 Z1970 118),Z5982,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2773 118),Z6831,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z581,Z4854,(R Z7516 u116 116),Z581⟩,⟨Z1413,Z5352,Z1413,Z1413⟩,⟨Z2166,Z6206,Z2166,Z2166⟩,⟨Z2999,(R Z6992 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4995,Z7650,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1530 32),Z5488,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R Z6460 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,Z7127,Z3191,Z3191⟩⟩,⟨⟨Z1101,(R Z5094 u78 78),Z7766,Z1101⟩,⟨Z1749,Z5692,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z6662 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3534,Z7250,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3656,(R Z7281 u116 116),Z161⟩,⟨(R u118 Z1140 118),(R Z5128 u78 78),Z7801,(R u118 Z1140 118)⟩,⟨Z1843,Z5737,Z1843,Z1843⟩,⟨(R u48 Z2464 48),Z6745,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z391,(R Z4752 u78 78),(R Z7435 u99 99),Z391⟩,⟨Z1336,Z5253,Z1336,Z1336⟩,⟨(R u48 Z2041 48),Z6054,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6871 u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z4911 u78 78),Z7551,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1458 96),Z5398,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,Z6318,Z2192,Z2192⟩,⟨(R Z3051 u115 115),Z7039,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u51 Z943 51),Z5028,Z7687,(R u51 Z943 51)⟩,⟨(R u32 Z1580 32),Z5601,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z6525,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7157,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3741,Z7319,Z261⟩,⟨(R u119 Z1190 119),(R Z5147 u78 78),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5788,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2482 112),Z6783,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z4771,(R Z7460 u99 99),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨Z2084,Z6110,Z2084,Z2084⟩,⟨(R u113 Z2936 113),Z6910,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z694,Z4935,Z7594,Z694⟩,⟨Z1485,Z5439,Z1485,Z1485⟩,⟨Z2225,Z6369,Z2225,Z2225⟩,⟨Z3115,(R Z7073 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z1003,(R Z5061 u78 78),Z7710,Z1003⟩,⟨(R u32 Z1630 32),Z5633,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2345,(R Z6570 u99 99),Z2345,Z2345⟩,⟨Z3397,(R Z7193 u99 99),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z310,Z3831,Z7352,Z310⟩,⟨(R u96 Z1236 96),(R Z5176 u78 78),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6809 u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z545,Z4807,Z7498,Z545⟩,⟨Z1395,Z5318,Z1395,Z1395⟩,⟨Z2143,Z6178,Z2143,Z2143⟩,⟨Z2984,(R Z6965 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z762,Z4970,Z7632,Z762⟩,⟨Z1512,Z5466,Z1512,Z1512⟩,⟨(R u48 Z2255 48),Z6422,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z7109 u99 99),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z5078 u78 78),Z7741,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1649 96),Z5667,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z6600 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R Z7229 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3880,(R Z7385 u116 116),(R Z350 u69 69)⟩,⟨(R Z1302 u81 81),Z5214,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1988,(R Z5994 u99 99),Z1988,Z1988⟩,⟨(R u118 Z2777 118),Z6837,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z591,Z4866,(R Z7525 u116 116),Z591⟩,⟨(R u32 Z1420 32),Z5357,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,Z6222,Z2171,Z2171⟩,⟨Z3009,(R Z7001 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5003,(R Z7657 u99 99),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1534 32),Z5499,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R Z6469 u116 116),Z2302,Z2302⟩,⟨Z3203,Z7134,Z3203,Z3203⟩⟩,⟨⟨(R Z1119 u54 54),(R Z5100 u78 78),(R (R Z7770 u99 99) u116 116),(R Z1119 u54 54)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5707,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),(R Z6672 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,Z7256,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3675,Z7292,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1151,(R Z5133 u78 78),Z7815,Z1151⟩,⟨(R (R Z1867 u99 99) u116 116),Z5743,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u48 Z2468 48),Z6753,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z404,(R Z4756 u78 78),Z7443,Z404⟩,⟨Z1340,Z5261,Z1340,Z1340⟩,⟨(R u48 Z2050 48),(R Z6066 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6882,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z4915 u78 78),Z7568,(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨Z1472,Z5411,Z1472,Z1472⟩,⟨Z2202,(R Z6326 u116 116),Z2202,Z2202⟩,⟨Z3077,Z7045,Z3077,Z3077⟩⟩,⟨⟨Z967,Z5040,(R Z7691 u116 116),Z967⟩,⟨(R u96 Z1600 96),Z5610,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,Z6541,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7170,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3761,Z7335,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1203 32),(R Z5152 u78 78),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1924,Z5801,Z1924,Z1924⟩,⟨(R u112 Z2487 112),Z6791,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4776,Z7472,(R (R Z511 u66 66) u78 78)⟩,⟨Z1372,Z5284,Z1372,Z1372⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6126,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2946,(R Z6926 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z735,Z4943,(R Z7598 u99 99),Z735⟩,⟨Z1498,Z5445,Z1498,Z1498⟩,⟨(R Z2237 u99 99),Z6393,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7083,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1015,(R Z5065 u78 78),Z7716,Z1015⟩,⟨(R u32 Z1636 32),Z5641,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),(R (R Z6577 u99 99) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3434,Z7205,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z3860,Z7359,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1244 96),(R Z5181 u78 78),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u118 Z1958 118),Z5951,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u51 Z2633 51),(R Z6820 u99 99),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u67 Z555 67),Z4812,(R Z7503 u99 99),(R u67 Z555 67)⟩,⟨Z1401,Z5331,Z1401,Z1401⟩,⟨Z2150,Z6188,Z2150,Z2150⟩,⟨Z2988,Z6975,Z2988,Z2988⟩⟩,⟨⟨Z766,Z4982,Z7636,Z766⟩,⟨Z1516,Z5470,Z1516,Z1516⟩,⟨(R u112 Z2269 112),(R Z6428 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3164,Z7115,Z3164,Z3164⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z5082 u78 78),Z7747,(R (R Z1090 u81 81) u117 117)⟩,⟨(R u96 Z1653 96),Z5673,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨Z3510,Z7235,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z357,Z3884,Z7397,Z357⟩,⟨Z1307,Z5226,Z1307,Z1307⟩,⟨(R Z2002 u55 55),Z6002,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6845,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z605,Z4873,(R Z7532 u99 99),Z605⟩,⟨(R u32 Z1430 32),Z5368,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,(R Z6258 u99 99),Z2178,Z2178⟩,⟨Z3028,(R Z7007 u99 99),Z3028,Z3028⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5011,(R Z7661 u116 116),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1549 96),Z5537,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2307,Z6486,Z2307,Z2307⟩,⟨Z3223,(R (R Z7139 u99 99) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u118 Z1125 118),(R Z5107 u78 78),(R (R Z7776 u99 99) u116 116),(R u118 Z1125 118)⟩,⟨(R u51 Z1773 51),Z5715,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2433 112),Z6719,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3575,(R Z7262 u99 99),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37602 ok37602)
