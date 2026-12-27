import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s14605 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 8560172030501967134728) (lf 1155209) (lf 1155209)) (node (lf 401441) (lf 1062964968700084306) (lf 401441) (lf 401441)) (lf 9150634525732254580904) (lf 7600959361861928157208)) (node (node (lf 13745439023113) (lf 107762475450436) (lf 13745439023113) (lf 13745439023113)) (lf 130305886871749) (lf 1153058409375531192) (lf 8855193846986918133790)) (node (node (lf 22542605918217) (lf 909818394260586518) (lf 22542605918217) (lf 22542605918217)) (lf 14295916693) (lf 3211559) (lf 8855392018564662329398)) (node (node (lf 65424633258023) (lf 1125991174495420454) (lf 65424633258023) (lf 65424633258023)) (lf 14832738461) (lf 3473791) (lf 111061480144916))) (node (node (node (lf 1188989886728962057) (lf 9530605686) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1613893) (lf 9298226494919463764140) (lf 6715326497336932417564)) (node (node (lf 1279055281669775380) (lf 137448483930162) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 114912858300615) (lf 115457138711704186097745982) (lf 6420241649148895789096)) (node (node (lf 8560118009301034107016) (lf 945838393039405078) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8191327264458147414166) (lf 3342661) (lf 9298122896727891165262)) (node (node (lf 12416639129) (lf 1071964470836232242) (lf 12416639129) (lf 12416639129)) (lf 17114587295) (lf 7379409277394614468624) (lf 111061681578020))) (node (node (node (lf 95668115996815) (lf 107761535320114) (lf 95668115996815) (lf 95668115996815)) (lf 126458200129735) (lf 111225898279995991998988336) (lf 9297942725255005323292)) (node (node (lf 122608365592719) (lf 1062964970310697042) (lf 122608365592719) (lf 122608365592719)) (lf 7583965263) (lf 3449251) (lf 9298059825442386935848)) (node (node (lf 131403384938639) (lf 1044943975536721990) (lf 131403384938639) (lf 131403384938639)) (lf 16711885001) (lf 3408225) (lf 738678858701897736)) (node (node (lf 12685107381) (lf 1044950569250865202) (lf 12685107381) (lf 12685107381)) (lf 1712289) (lf 9150485859658302554128) (lf 76974941159432))) (node (node (node (lf 12147990677) (lf 13557137526) (lf 12147990677) (lf 12147990677)) (lf 7969930299079227113608) (lf 1007699) (lf 8855364982673246896156)) (node (node (lf 160532187676709) (lf 891794097999233044) (lf 160532187676709) (lf 160532187676709)) (lf 8855378520966094717072) (lf 3522841) (lf 7896161321232462676012)) (node (node (lf 11879686289) (lf 8560172045895129923620) (lf 11879686289) (lf 11879686289)) (lf 138003407855771) (lf 3539313) (lf 10805674102)) (node (node (lf 12819325111) (lf 945863681806843972) (lf 12819325111) (lf 12819325111)) (lf 15638257863) (lf 7600770210677578252312) (lf 84671522553864)))) (node (node (node (node (lf 1220749) (lf 1126010966644834312) (lf 1220749) (lf 1220749)) (lf 1564857) (lf 16846266603) (lf 9298059816646293913624)) (node (node (lf 101715094462601) (lf 90169483345956) (lf 101715094462601) (lf 101715094462601)) (lf 130305886871693) (lf 1144052860663447770) (lf 7822239229252087496734)) (node (node (lf 89464347826477860678582280) (lf 111060741144598) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14832803989) (lf 3522857) (lf 9372026953419035902006)) (node (node (lf 101717107859607) (lf 8781541983078813581350) (lf 101717107859607) (lf 101717107859607)) (lf 8523604055) (lf 7379382255796850196496) (lf 738678859641421846))) (node (node (node (lf 13490266249) (lf 10335911986) (lf 13490266249) (lf 13490266249)) (lf 117111747322053) (lf 69826438094895) (lf 8855148809891132719132)) (node (node (lf 121506572230805) (lf 1062957273729302596) (lf 121506572230805) (lf 121506572230805)) (lf 114912858267791) (lf 140204578693311) (lf 9297942731852075089960)) (node (node (lf 130304007577765) (lf 90170289209380) (lf 130304007577765) (lf 130304007577765)) (lf 5973401673) (lf 3342663) (lf 9371909876321398472788)) (node (node (lf 12416524441) (lf 945864778902454322) (lf 12416524441) (lf 12416524441)) (lf 761937) (lf 7895963147455695224848) (lf 10805493810))) (node (node (node (lf 113261375897743) (lf 127552744914994) (lf 113261375897743) (lf 113261375897743)) (lf 40136939708425) (lf 132507192107217) (lf 7896026204447548293148)) (node (node (lf 270367) (lf 1126027459721904232) (lf 270367) (lf 270367)) (lf 5436416017) (lf 3178761) (lf 9298086847040151207976)) (node (node (lf 1450033) (lf 1126029659550466156) (lf 1450033) (lf 1450033)) (lf 121510733439179) (lf 3514795) (lf 10805690508)) (node (node (lf 12685058221) (lf 1126015363751493682) (lf 12685058221) (lf 12685058221)) (lf 1925351) (lf 8855391997673941401616) (lf 1125976881784373256))) (node (node (node (lf 30238650343447) (lf 115458117124178) (lf 30238650343447) (lf 30238650343447)) (lf 129207314784459) (lf 16711852213) (lf 8855401011470265925660)) (node (node (lf 1026919682631073957) (lf 8560235087493820203028) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 119861130461395) (lf 3473693) (lf 8855337970971087274030)) (node (node (lf 16174686353) (lf 1044946175231066148) (lf 16174686353) (lf 16174686353)) (lf 9224371956933029609626) (lf 3219847) (lf 90170759168036)) (node (node (lf 12819292335) (lf 111063962927174) (lf 12819292335) (lf 12819292335)) (lf 15503777959) (lf 6715371531134182948888) (lf 1125984578365767688)))) (node (node (node (node (lf 1613973) (lf 1044909888260341768) (lf 1613973) (lf 1613973)) (lf 1548473) (lf 16846250187) (lf 8855364980474223640600)) (node (node (lf 7969822190145161576584) (lf 882796795959738406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8117504253868195217548) (lf 14020102025499227422780) (lf 9371873817837565493278)) (node (node (lf 128104984289447) (lf 82471291338774) (lf 128104984289447) (lf 128104984289447)) (lf 65426780905495) (lf 3375425) (lf 7896161336625625464904)) (node (node (lf 101167352037526) (lf 1044926380934758438) (lf 101167352037526) (lf 101167352037526)) (lf 8523603999) (lf 9297843639466133225488) (lf 1044923634303172630))) (node (node (node (lf 10537279629) (lf 137449289384058) (lf 10537279629) (lf 10537279629)) (lf 47834058006599) (lf 132507192058031) (lf 7600815248872875294748)) (node (node (lf 8117414157133615890572) (lf 1062958373240930374) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 113813078204559) (lf 1056893) (lf 7822239234749645635624)) (node (node (lf 846773498580074636) (lf 13557252146) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120901657) (lf 3359055) (lf 9298239994716249522262)) (node (node (lf 138001394393243) (lf 108859570569266) (lf 138001394393243) (lf 138001394393243)) (lf 1827033) (lf 9297942718657935556624) (lf 111063829061700))) (node (node (node (lf 114908697059465) (lf 111063828889668) (lf 114908697059465) (lf 114908697059465)) (lf 114912455614661) (lf 9445818464107210014928) (lf 7600959364060951412764)) (node (node (lf 1319071) (lf 6124994653782087483412) (lf 1319071) (lf 1319071)) (lf 16174948559) (lf 3457297) (lf 9298113868637915480104)) (node (node (lf 3288702993) (lf 7231871364596804927524) (lf 3288702993) (lf 3288702993)) (lf 138003542139035) (lf 3309929) (lf 90170759151652)) (node (node (lf 16980091037) (lf 130849803452466) (lf 16980091037) (lf 16980091037)) (lf 15638241477) (lf 5829873772398985314328) (lf 945833996200853512))) (node (node (node (lf 1252047979033067543) (lf 137448349712502) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 128657491853515) (lf 138555109966036) (lf 9372026939125384740892)) (node (node (lf 161631833489447) (lf 9224416953340374351892) (lf 161631833489447) (lf 161631833489447)) (lf 1744981) (lf 3440927) (lf 9298113871936450363438)) (node (node (lf 29140480991253) (lf 9224416962136467374116) (lf 29140480991253) (lf 29140480991253)) (lf 8389369885) (lf 3441021) (lf 115459526606930)) (node (node (lf 17114325167) (lf 1126008766682021958) (lf 17114325167) (lf 17114325167)) (lf 1621361843598065704) (lf 9297915701458217795608) (lf 747672312853348360)))) (node (node (node (node (lf 22541666230281) (lf 9530605618) (lf 22541666230281) (lf 22541666230281)) (lf 1515697) (lf 132507057873069) (lf 8855401009271242670104)) (node (node (lf 102265185861787) (lf 13557153842) (lf 102265185861787) (lf 102265185861787)) (lf 8707854109071898083468) (lf 16980484285) (lf 9298122870339612098590)) (node (node (lf 6789194545579406164104) (lf 882787998256103446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 122609976631495) (lf 3547567) (lf 9298122893429356281928)) (node (node (lf 3825541145) (lf 891820483057057842) (lf 3825541145) (lf 3825541145)) (lf 14967070879) (lf 7895909104260166680592) (lf 107762945310788))) (node (node (node (lf 13758734477) (lf 90169349685284) (lf 13758734477) (lf 13758734477)) (lf 127008023060679) (lf 9372026984762365821102) (lf 9371702679952213475356)) (node (node (lf 87421577519247) (lf 130855440859246) (lf 87421577519247) (lf 87421577519247)) (lf 131405532684431) (lf 2105597) (lf 9371765736944066543656)) (node (node (lf 7449468967) (lf 130852219371570) (lf 7449468967) (lf 7449468967)) (lf 14564384921) (lf 3490133) (lf 88520216608776)) (node (node (lf 4094074909) (lf 129755928952882) (lf 4094074909) (lf 4094074909)) (lf 1810641) (lf 7600959357463881646096) (lf 115462278226002))) (node (node (node (lf 29139004497941) (lf 945864782794866758) (lf 29139004497941) (lf 29139004497941)) (lf 128107668906183) (lf 9445818463007429755056) (lf 9298059818845317169180)) (node (node (lf 1351717) (lf 909834886801031188) (lf 1351717) (lf 1351717)) (lf 14027432081) (lf 3277079) (lf 9371909852132142661672)) (node (node (lf 11879702701) (lf 945846087204618276) (lf 11879702701) (lf 11879702701)) (lf 138003676356811) (lf 3408241) (lf 115459526590546)) (node (node (lf 8523341879) (lf 1126010970671366212) (lf 8523341879) (lf 8523341879)) (lf 15906676901) (lf 7895909108658213191704) (lf 7748299118475156291592))) (node (node (node (lf 117658348617879) (lf 84672462831638) (lf 117658348617879) (lf 117658348617879)) (lf 114912724082885) (lf 69826975031351) (lf 7379454321087469649950)) (node (node (lf 126455515512999) (lf 7231862349700968775702) (lf 126455515512999) (lf 126455515512999)) (lf 14564368595) (lf 3195173) (lf 7822347328837284118582)) (node (node (lf 12148056213) (lf 945847186716246054) (lf 12148056213) (lf 12148056213)) (lf 14832853149) (lf 3359103) (lf 1157515274120101908)) (node (node (lf 516129) (lf 130855440662638) (lf 516129) (lf 516129)) (lf 132506789159081) (lf 7600878297068635340824) (lf 74774709944328))))) (node (node (node (node (node (lf 1220745) (lf 909835985507368968) (lf 1220745) (lf 1220745)) (node (lf 1056817) (lf 1071972167954841682) (lf 1056817) (lf 1056817)) (lf 9150666052579047833768) (lf 7822320290746845429784)) (node (node (lf 84628054252200188107210772) (lf 115459056844882) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 112713566560397) (lf 2056315) (lf 9297915704756752678942)) (node (node (lf 57727112241189) (lf 7748380190965030502422) (lf 57727112241189) (lf 57727112241189)) (lf 14564368581) (lf 3260711) (lf 9298113876334496874550)) (node (node (lf 65424633258007) (lf 8560172046994641551398) (lf 65424633258007) (lf 65424633258007)) (lf 16980353181) (lf 3506559) (lf 945844442366623764))) (node (node (node (lf 10268844169) (lf 137448484077690) (lf 10268844169) (lf 10268844169)) (lf 178125984563269) (lf 1957999) (lf 7379409283991684235292)) (node (node (lf 1279072873855819796) (lf 891820487888912452) (lf 1279072873855819796) (lf 1279072873855819796)) (lf 131405666967755) (lf 115457138711701987074490430) (lf 6715398561528040243240)) (node (node (lf 385069) (lf 1044917584841736214) (lf 385069) (lf 385069)) (lf 999917878962077846) (lf 3162439) (lf 9298239990318203011150)) (node (node (lf 16711622839) (lf 107760058925106) (lf 16711622839) (lf 16711622839)) (lf 778333) (lf 7822131135164449013776) (lf 107762944606258))) (node (node (node (lf 113260302041231) (lf 108861046964274) (lf 113260302041231) (lf 113260302041231)) (lf 126458200178887) (lf 111225898279995991730552880) (lf 7379508363183486566428)) (node (node (lf 8191210140627843104918) (lf 1071972169565454418) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465169) (lf 3482023) (lf 7822347321140702724136)) (node (node (lf 1071953480082833550) (lf 13557252214) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14564270233) (lf 3440993) (lf 88519813251080)) (node (node (lf 12685107373) (lf 1062964968028782642) (lf 12685107373) (lf 12685107373)) (lf 9445732885817342951584) (lf 9298059812248247402512) (lf 111060070760456))) (node (node (node (lf 14295474325) (lf 137452510609530) (lf 14295474325) (lf 14295474325)) (lf 8560262142083443753096) (lf 1007667) (lf 7896161312436369653788)) (node (node (lf 99517413531813) (lf 945866982354993172) (lf 99517413531813) (lf 99517413531813)) (lf 1728595) (lf 3375389) (lf 9298122878036193493036)) (node (node (lf 16174686381) (lf 8781532974780047196196) (lf 16174686381) (lf 16174686381)) (lf 138003407790235) (lf 3424633) (lf 137449759146106)) (node (node (lf 12819325103) (lf 9224434994127162933316) (lf 12819325103) (lf 12819325103)) (lf 15638257831) (lf 7822131139562495524888) (lf 891797397742075912)))) (node (node (node (node (lf 1351821) (lf 8560235080896750436360) (lf 1351821) (lf 1351821)) (lf 1564849) (lf 15906726091) (lf 9371846792941266337816)) (node (node (lf 119309428007063) (lf 945846091231412260) (lf 119309428007063) (lf 119309428007063)) (lf 130306155323589) (lf 1144052860663447738) (lf 9297978755151535980574)) (node (node (lf 101716168335525) (lf 945838390623223830) (lf 101716168335525) (lf 101716168335525)) (lf 8117540287063797563540) (lf 3162419) (lf 7822347338732888768584)) (node (node (lf 105015642742935) (lf 891803993603883046) (lf 105015642742935) (lf 105015642742935)) (lf 6376054815) (lf 7600743184681767469072) (lf 747686058896179222))) (node (node (node (lf 110511187435657) (lf 108861987061830) (lf 110511187435657) (lf 110511187435657)) (lf 14295867589) (lf 132507192090799) (lf 9371657643955939688476)) (node (node (lf 121506572230797) (lf 1071964472984059972) (lf 121506572230797) (lf 121506572230797)) (lf 131405666967695) (lf 1153061709118423230) (lf 9371729708147047514152)) (node (node (lf 130304007577741) (lf 1125990077131866148) (lf 130304007577741) (lf 130304007577741)) (lf 5973385289) (lf 3490121) (lf 9298239993616737894484)) (node (node (lf 16711622809) (lf 1044943972181000242) (lf 16711622809) (lf 16711622809)) (lf 663585) (lf 8855193839290336739344) (lf 17247944754))) (node (node (node (lf 1225023082331373585) (lf 129751768203314) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 57729259986953) (lf 132507192107185) (lf 8855256896282189807644)) (node (node (lf 270365) (lf 1126029658745159788) (lf 270365) (lf 270365)) (lf 7583965201) (lf 3211529) (lf 9371873823335123632168)) (node (node (lf 3288719405) (lf 1126030759062093934) (lf 3288719405) (lf 3288719405)) (lf 138003542139091) (lf 3539297) (lf 88520619294740)) (node (node (lf 12685058205) (lf 127551268519986) (lf 12685058205) (lf 12685058205)) (lf 15705358564) (lf 9298113855443775946768) (lf 84671925911560))) (node (node (node (lf 47830836387863) (lf 127552745029736) (lf 47830836387863) (lf 47830836387863)) (lf 1053962173398221003) (lf 16980418773) (lf 9298122869240100470812)) (node (node (lf 1368103) (lf 8707809040083765051412) (lf 1368103) (lf 1368103)) (lf 14363033811) (lf 3490077) (lf 9298059828740921819182)) (node (node (lf 8855234388183685070992) (lf 111061681225764) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8389369941) (lf 3375485) (lf 10805690418)) (node (node (lf 12819292319) (lf 1126010970805583942) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 7379454317788934766616) (lf 738665109035188232)))) (node (node (node (node (lf 1613989) (lf 9224416946743304585224) (lf 1613989) (lf 1613989)) (lf 1548465) (lf 1126030764565946570) (lf 7896161310237346398232)) (node (node (lf 7969822190145161560200) (lf 1071947980309643302) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8707800064226900869260) (lf 114852675792889672121417788) (lf 7896161313535881281566)) (node (node (lf 101716168335497) (lf 1125982378402398230) (lf 101716168335497) (lf 101716168335497)) (lf 119311441748167) (lf 3408193) (lf 8855392028460266979400)) (node (node (lf 104465886920854) (lf 9224416963235979001894) (lf 104465886920854) (lf 104465886920854)) (lf 14967070935) (lf 6198808649475800924176) (lf 1157552657650221078))) (node (node (node (lf 13758505101) (lf 90169349128228) (lf 13758505101) (lf 13758505101)) (lf 179225630408775) (lf 140203773452495) (lf 7822176177757792567324)) (node (node (lf 1302559) (lf 108861181575238) (lf 1302559) (lf 1302559)) (lf 122609439694991) (lf 1056889) (lf 7896026211044618059816)) (node (node (lf 1062952877965025444) (lf 115459056353330) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14564384981) (lf 3375445) (lf 9372081014206750490710)) (node (node (lf 138001528610971) (lf 1126008766681628722) (lf 138001528610971) (lf 138001528610971)) (lf 1827025) (lf 7379508356586416799760) (lf 945863684692525124))) (node (node (node (lf 7674638256168252850316) (lf 945863683283238980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128106595147973) (lf 9445818464107210014896) (lf 7822320292945868685340)) (node (node (lf 1319069) (lf 909809598033215508) (lf 1319069) (lf 1319069)) (lf 14027448465) (lf 3490065) (lf 9371900844932887904296)) (node (node (lf 3288670225) (lf 882795691481907236) (lf 3288670225) (lf 3288670225)) (lf 122610245066955) (lf 3342697) (lf 141298251169828)) (node (node (lf 1564735) (lf 137447141720114) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 6715317487938654404632) (lf 1125977981296001032))) (node (node (node (lf 1252047979033116695) (lf 84672328613908) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 128657491869899) (lf 138555109966004) (lf 9372080982320913285148)) (node (node (lf 161631833538599) (lf 1125981278891327508) (lf 161631833538599) (lf 161631833538599)) (lf 46734814781461) (lf 3490079) (lf 9371900848231422787630)) (node (node (lf 12416622757) (lf 1125990074984349732) (lf 12416622757) (lf 12416622757)) (lf 14832853205) (lf 3473789) (lf 725162013311025172)) (node (node (lf 17114325151) (lf 115462277873746) (lf 17114325151) (lf 17114325151)) (lf 136905372803303) (lf 7379472332187444281368) (lf 891787497708077064)))) (node (node (node (node (lf 40133852274697) (lf 108861181755462) (lf 40133852274697) (lf 40133852274697)) (lf 1515681) (lf 139104396091597) (lf 9298122867041077215256)) (node (node (lf 119857371906203) (lf 115458251046962) (lf 119857371906203) (lf 119857371906203)) (lf 1695823) (lf 9445872513899808129212) (lf 9371909846634584522782)) (node (node (lf 8560118009301034123428) (lf 111060741701654) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 122609976631447) (lf 3178821) (lf 9298239987019668127816)) (node (node (lf 8120639513) (lf 111063828299826) (lf 8120639513) (lf 8120639513)) (lf 14967038159) (lf 8855139796094808195088) (lf 108862456938566))) (node (node (node (lf 112711552966797) (lf 882796795825520678) (lf 112711552966797) (lf 112711552966797)) (lf 127008023109831) (lf 9372026984762097385646) (lf 7895981168451274506268)) (node (node (lf 105014032031887) (lf 13557153910) (lf 105014032031887) (lf 105014032031887)) (lf 131406606491791) (lf 2105593) (lf 7600959370658021179432)) (node (node (lf 97318524477583) (lf 10335731762) (lf 97318524477583) (lf 97318524477583)) (lf 14564368585) (lf 3539285) (lf 725160912994074632)) (node (node (lf 4094009373) (lf 130855440597042) (lf 4094009373) (lf 4094009373)) (lf 1810593) (lf 7822320286348798918672) (lf 17248632950))) (node (node (node (lf 46731190542357) (lf 108861047357510) (lf 46731190542357) (lf 46731190542357)) (lf 119310502125705) (lf 1007735) (lf 9371846795140289593372)) (node (node (lf 29140078370853) (lf 7748515297854340235284) (lf 29140078370853) (lf 29140078370853)) (lf 16174948553) (lf 3326231) (lf 9298239969427482083368)) (node (node (lf 11879702673) (lf 90167872733220) (lf 11879702673) (lf 11879702673)) (lf 138003676356763) (lf 3457393) (lf 141301338177618)) (node (node (lf 4228243487) (lf 8560235113882099269700) (lf 4228243487) (lf 4228243487)) (lf 1876165) (lf 8855139800492854706200) (lf 675614714251886600))) (node (node (node (lf 117659959230615) (lf 82472901951510) (lf 117659959230615) (lf 117659959230615)) (lf 130306155323595) (lf 2039929) (lf 7600815249972386922526)) (node (node (lf 126456052383911) (lf 909817294748942358) (lf 126456052383911) (lf 126456052383911)) (lf 121510330785989) (lf 3309861) (lf 9298086854736732602422)) (node (node (lf 846777897163456660) (lf 1044926379994791974) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832804045) (lf 3383707) (lf 747686058761961492)) (node (node (lf 499769) (lf 137452510462070) (lf 499769) (lf 499769)) (lf 9150666052579048063176) (lf 9297978751853001097240) (lf 1125974681821003784))))) (node (node (node (node (node (lf 1351817) (lf 7748524298456525225992) (lf 1351817) (lf 1351817)) (node (lf 96718788214909369626001440) (lf 1126015363751788626) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9150666052578913616040) (lf 7896107267041817853976)) (node (node (lf 84628054252200188107210760) (lf 127553684750440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 130306960629963) (lf 139105067032763) (lf 7379517371482252951582)) (node (node (lf 57727112241161) (lf 747680009434742806) (lf 57727112241161) (lf 57727112241161)) (lf 14564368533) (lf 3309863) (lf 9371900852629469298742)) (node (node (lf 65424633159703) (lf 8707745999584586399782) (lf 65424633159703) (lf 65424633159703)) (lf 1826911) (lf 3539327) (lf 1044923634168954900))) (node (node (node (lf 11342585993) (lf 111060607664148) (lf 11342585993) (lf 11342585993)) (lf 178126521434181) (lf 69826572574799) (lf 7822131141761518780444)) (node (node (lf 1279072875734892573) (lf 111063828906052) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 114912858300559) (lf 140204578824415) (lf 7379481348182792060968)) (node (node (lf 1417261) (lf 1071939182606008342) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3211591) (lf 8855401042256591503444)) (node (node (lf 12416622761) (lf 1126007667169984562) (lf 12416622761) (lf 12416622761)) (lf 778329) (lf 7379454313390888255504) (lf 13557309490))) (node (node (node (lf 113261375783055) (lf 13557137458) (lf 113261375783055) (lf 113261375783055)) (lf 1646665) (lf 111225898279994892218925104) (lf 7379517370382741323804)) (node (node (lf 8191210140627843104910) (lf 115458251341906) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448785) (lf 3514795) (lf 7896134297435675148328)) (node (node (lf 1071961176731410574) (lf 1062964971116003410) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711884953) (lf 3473761) (lf 111061480046600)) (node (node (lf 12685107357) (lf 1071972167417741362) (lf 12685107357) (lf 12685107357)) (lf 1892581) (lf 9371846788543219826704) (lf 945832896689225736))) (node (node (node (lf 954862087519273109) (lf 1044950571666964562) (lf 954862087519273109) (lf 954862087519273109)) (lf 120410416455883) (lf 679987) (lf 8855392004271011168284)) (node (node (lf 12148088997) (lf 111060607483924) (lf 12148088997) (lf 12148088997)) (lf 5839167571) (lf 3391773) (lf 7822239238048180518958)) (node (node (lf 11879653521) (lf 909835987386417188) (lf 11879653521) (lf 11879653521)) (lf 9224371956933029675210) (lf 3449251) (lf 88520619311124)) (node (node (lf 12819325087) (lf 1071964471373447236) (lf 12819325087) (lf 12819325087)) (lf 16040911047) (lf 9297870665461944008728) (lf 945840593270620168)))) (node (node (node (node (lf 1613965) (lf 8707809033486695284744) (lf 1613965) (lf 1613965)) (lf 1564833) (lf 16846282987) (lf 7822347312344609701912)) (node (node (lf 7969714099905612644488) (lf 1071946880798015524) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 130306155323533) (lf 1135045110511911098) (lf 7822320294045380313118)) (node (node (lf 128104447402149) (lf 1044917583901769750) (lf 128104447402149) (lf 128104447402149)) (lf 1761367) (lf 3424567) (lf 8855365006862502707272)) (node (node (lf 104465954168998) (lf 111061815443494) (lf 104465954168998) (lf 104465954168998)) (lf 8523604047) (lf 7822104113566684741648) (lf 88520752775190))) (node (node (node (lf 110512261177481) (lf 115459056828498) (lf 110512261177481) (lf 110512261177481)) (lf 1026937276964864197) (lf 140203907735783) (lf 6715371533333206204444)) (node (node (lf 8117414157133615939732) (lf 1126007668512604228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 122609439695047) (lf 1153061708313116862) (lf 7379508369780556333096)) (node (node (lf 130303739076749) (lf 1125991176643493926) (lf 130303739076749) (lf 130303739076749)) (lf 5973385241) (lf 3539273) (lf 9372026969911710318676)) (node (node (lf 9150418326558640242840) (lf 1062958370958917682) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 106390194915959185433296928) (lf 9297915697060171284496) (lf 141304022384690))) (node (node (node (lf 10035389090458612408328) (lf 9396207666) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 57729259970569) (lf 132507057856721) (lf 9297978754052024352796)) (node (node (lf 270361) (lf 137448483930230) (lf 270361) (lf 270361)) (lf 14027448525) (lf 3326217) (lf 7896161319033439420456)) (node (node (lf 3288719401) (lf 137449289236598) (lf 3288719401) (lf 3288719401)) (lf 121510733439131) (lf 3178857) (lf 88520753512470)) (node (node (lf 16980091061) (lf 1126027458379579442) (lf 16980091061) (lf 16980091061)) (lf 15906709733) (lf 9298122862643030704144) (lf 78074452787208))) (node (node (node (lf 47832447000599) (lf 129751768285292) (lf 47832447000599) (lf 47832447000599)) (lf 119860593524939) (lf 16980287669) (lf 9371909845535072895004)) (node (node (lf 30239724216359) (lf 8781596016378737475604) (lf 30239724216359) (lf 30239724216359)) (lf 14631469267) (lf 3359007) (lf 9298086850338686091310)) (node (node (lf 1378133375436881971) (lf 1126010968523882532) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6241820701) (lf 3391869) (lf 107762945212484)) (node (node (lf 17114325175) (lf 8560235114981610897478) (lf 17114325175) (lf 17114325175)) (lf 62129453998121) (lf 7895963151853741735960) (lf 7231862342004387381256)))) (node (node (node (node (lf 882795696851353736) (lf 1125974681821560840) (lf 882795696851353736) (lf 882795696851353736)) (lf 1548449) (lf 1941613) (lf 8855392002071987912728)) (node (node (lf 120409073885339) (lf 107761669537842) (lf 120409073885339) (lf 120409073885339)) (lf 8707854109071898132620) (lf 14020102025498287898684) (lf 8855392005370522796062)) (node (node (lf 128105521160359) (lf 909834886935248918) (lf 128105521160359) (lf 128105521160359)) (lf 119311441748119) (lf 3440961) (lf 9298113886230101524552)) (node (node (lf 3825655849) (lf 1062940779444273190) (lf 3825655849) (lf 3825655849)) (lf 14967070927) (lf 7379400270195359711248) (lf 90170759266340))) (node (node (node (lf 112711552868493) (lf 945846091097194532) (lf 112711552868493) (lf 112711552868493)) (lf 179226167279687) (lf 9372026984762366017742) (lf 7895963154052764991516)) (node (node (lf 1288081174635479071) (lf 115462278070354) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 131405532717199) (lf 1056881) (lf 8855256902879259574312)) (node (node (lf 1062952877965025420) (lf 127553684439090) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564384969) (lf 3424597) (lf 9372081028500401651824)) (node (node (lf 104466222637210) (lf 115462277578802) (lf 104466222637210) (lf 104466222637210)) (lf 1826977) (lf 7379517363785671557136) (lf 107762945015876))) (node (node (node (lf 7674638256168252833928) (lf 107761535729732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128107132035271) (lf 9445818464107209818288) (lf 7896107269240841109532)) (node (node (lf 1319065) (lf 111060606926868) (lf 1319065) (lf 1319065)) (lf 14027432137) (lf 3522833) (lf 8855401018067335692328)) (node (node (lf 7583703081) (lf 891802890870865956) (lf 7583703081) (lf 7583703081)) (lf 138003676356819) (lf 3285391) (lf 91270270779430)) (node (node (lf 4228309039) (lf 7748524331441874059332) (lf 4228309039) (lf 4228309039)) (lf 1941733) (lf 7379400274593406222360) (lf 5534689829625983565832))) (node (node (node (lf 118208171548823) (lf 81373390323732) (lf 118208171548823) (lf 118208171548823)) (lf 1679437) (lf 136354744402100) (lf 6420223629252828135454)) (node (node (lf 100617059377319) (lf 84672462077974) (lf 100617059377319) (lf 100617059377319)) (lf 12544200349672429731860) (lf 3522847) (lf 9298122879135705120814)) (node (node (lf 12685058213) (lf 891803990382493734) (lf 12685058213) (lf 12685058213)) (lf 14832853197) (lf 3506557) (lf 88521022013460)) (node (node (lf 516157) (lf 127556905779304) (lf 516157) (lf 516157)) (lf 136904835915977) (lf 7379508360984463310872) (lf 111059801620488)))) (node (node (node (node (lf 40134926016521) (lf 13557153932) (lf 40134926016521) (lf 40134926016521)) (lf 1450145) (lf 9298240007368016167116) (lf 9371909843336049639448)) (node (node (lf 119859250954395) (lf 127552879132722) (lf 119859250954395) (lf 119859250954395)) (lf 1504262754990161999) (lf 69827243729007) (lf 9298239963929923944478)) (node (node (lf 8560081976655523119240) (lf 1126010967584358422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211661586583) (lf 3195205) (lf 7896161339924160348238)) (node (node (lf 12416639157) (lf 945863679390810162) (lf 12416639157) (lf 12416639157)) (lf 17114587351) (lf 9297861653864642740240) (lf 13557309594))) (node (node (node (lf 918828892453732493) (lf 945847190608822310) (lf 918828892453732493) (lf 918828892453732493)) (lf 117661570236615) (lf 9372022478413690945710) (lf 7822203199355556839452)) (node (node (lf 122606218076303) (lf 137452510625914) (lf 122606218076303) (lf 122606218076303)) (lf 1712209) (lf 2105585) (lf 7896107275837910876200)) (node (node (lf 131403519221903) (lf 137449289236530) (lf 131403519221903) (lf 131403519221903)) (lf 16711885013) (lf 3318163) (lf 725162012505718792)) (node (node (lf 8389107757) (lf 13556957234) (lf 8389107757) (lf 8389107757)) (lf 1777873) (lf 7896107262643771342864) (lf 137452510781562))) (node (node (node (lf 46732801187861) (lf 1126008767890014278) (lf 46732801187861) (lf 46732801187861)) (lf 128107132035269) (lf 974931) (lf 7822347314543632957468)) (node (node (lf 160531650773029) (lf 9224254823753788719124) (lf 160531650773029) (lf 160531650773029)) (lf 14027399313) (lf 3408153) (lf 9372026945722454507560)) (node (node (lf 16174686383) (lf 1125990074983792676) (lf 16174686383) (lf 16174686383)) (lf 138003407855819) (lf 3482023) (lf 127554154496104)) (node (node (lf 8523341871) (lf 8707809066472044118084) (lf 8523341871) (lf 8523341871)) (lf 1876133) (lf 6198817661073102192664) (lf 909809597227909128))) (node (node (node (lf 963870386419859607) (lf 111060741898262) (lf 963870386419859607) (lf 963870386419859607)) (lf 114912724082829) (lf 13872528070709319761976) (lf 7822176178857304195102)) (node (node (lf 126456052433063) (lf 7748371183765775745046) (lf 126456052433063) (lf 126456052433063)) (lf 14832804051) (lf 3326245) (lf 9371873831031705026614)) (node (node (lf 1499191) (lf 1062940778772709414) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 3408255) (lf 1157516373631746068)) (node (node (lf 466993) (lf 8707908153360427843666) (lf 466993) (lf 466993)) (lf 9150666052579048063144) (lf 9371765728147973521432) (lf 909834885995724808))))) (node (node (node (node (node (lf 1613961) (lf 111059802177544) (lf 1613961) (lf 1613961)) (node (lf 1564861) (lf 1126027458379694184) (lf 1564861) (lf 1564861)) (lf 16040960235) (lf 8855337958876459368472)) (node (node (lf 84628054252200188107194376) (lf 137449289400442) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 121509793849485) (lf 140204578660539) (lf 7600878300367170224158)) (node (node (lf 57727112224777) (lf 882787994900512790) (lf 57727112224777) (lf 57727112224777)) (lf 14832804037) (lf 3326247) (lf 9298239977124063477814)) (node (node (lf 93696104730989123407757334) (lf 7748524314949199642662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6376054863) (lf 5756068777307456864272) (lf 1125988427461771284))) (node (node (node (lf 13490135177) (lf 945838394515800086) (lf 13490135177) (lf 13490135177)) (lf 178126521466949) (lf 62129856700463) (lf 7895918118056491204636)) (node (node (lf 10478164998020239958036) (lf 945863683417456708) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 131405666967751) (lf 140204578824383) (lf 7822203205952626606120)) (node (node (lf 7315234853) (lf 1125982378402955286) (lf 7315234853) (lf 7315234853)) (lf 5973401685) (lf 3293511) (lf 9298122900026426048596)) (node (node (lf 16711622837) (lf 111063962533938) (lf 16711622837) (lf 16711622837)) (lf 778273) (lf 7600815242275805528080) (lf 17248632882))) (node (node (node (lf 927837191354318991) (lf 115458116829234) (lf 927837191354318991) (lf 927837191354318991)) (lf 57729259987013) (lf 132507192107241) (lf 7822239228152575868956)) (node (node (lf 8191210140627843072142) (lf 1126015365093998674) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7583965257) (lf 3547567) (lf 8855364989270316662824)) (node (node (lf 1071961176664227982) (lf 115459056648274) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9150562459341049888920) (lf 3490145) (lf 945844441561317384)) (node (node (lf 16980091067) (lf 115456640434226) (lf 16980091067) (lf 16980091067)) (lf 1925349) (lf 9298086833846011674640) (lf 76974941716488))) (node (node (node (lf 1237015) (lf 1062964970176479314) (lf 1237015) (lf 1237015)) (lf 129206509478091) (lf 16711983317) (lf 9371900838335818137628)) (node (node (lf 12148121765) (lf 1126010967450140692) (lf 12148121765) (lf 12148121765)) (lf 120410953392339) (lf 3440925) (lf 7822320302841473335342)) (node (node (lf 16174686377) (lf 891802894092255268) (lf 16174686377) (lf 16174686377)) (lf 8191345281055680184474) (lf 3187075) (lf 10805788814)) (node (node (lf 17114325179) (lf 1126007667170394180) (lf 17114325179) (lf 17114325179)) (lf 16040911015) (lf 9371657641756916432920) (lf 1044919785072951304)))) (node (node (node (node (lf 1351829) (lf 945830696458010632) (lf 1351829) (lf 1351829)) (lf 2105535) (lf 16040943819) (lf 7896134288639582126104)) (node (node (lf 7969822190145161576596) (lf 90169483903012) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 130306960629901) (lf 14020102025499227553884) (lf 8855337962174994251806)) (node (node (lf 97318121824393) (lf 1071939182068645910) (lf 97318121824393) (lf 97318121824393)) (lf 47834326425623) (lf 3350935) (lf 9298086864632337252424)) (node (node (lf 104465954168982) (lf 945847189132427302) (lf 104465954168982) (lf 104465954168982)) (lf 6375989279) (lf 7895891089861657165840) (lf 882794047717539862))) (node (node (node (lf 900812294652559497) (lf 10335912054) (lf 900812294652559497) (lf 900812294652559497)) (lf 1630279) (lf 132507192058063) (lf 7379454319987958022172)) (node (node (lf 8117414157133615939724) (lf 1044943974731415622) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 131405532717255) (lf 1056895) (lf 7379517376979811090472)) (node (node (lf 130304812884109) (lf 107762474844210) (lf 130304812884109) (lf 130304812884109)) (lf 5973286937) (lf 3457357) (lf 9372081013107238862932)) (node (node (lf 1531963) (lf 1071965570347876402) (lf 1531963) (lf 1531963)) (lf 1827037) (lf 7379481334988652527632) (lf 891820489163980868))) (node (node (node (lf 114908697059469) (lf 137448349712434) (lf 114908697059469) (lf 114908697059469)) (lf 99135754527527676485877768) (lf 132507057856689) (lf 9371765730346996776988)) (node (node (lf 270353) (lf 6051207677487115059220) (lf 270353) (lf 270353)) (lf 14027448521) (lf 3440913) (lf 8855392010868080934952)) (node (node (lf 7583703087) (lf 747687701452734500) (lf 7583703087) (lf 7583703087)) (lf 138003542139083) (lf 3211625) (lf 10805788812)) (node (node (lf 12684992669) (lf 129750291808306) (lf 12684992669) (lf 12684992669)) (lf 1908965) (lf 9298239956233342550032) (lf 111060204978184))) (node (node (node (lf 47832447049751) (lf 1126029658610942060) (lf 47832447049751) (lf 47832447049751)) (lf 128656686547147) (lf 15369674933) (lf 9298239962830412316700)) (node (node (lf 161631296618535) (lf 945837293527777300) (lf 161631296618535) (lf 161631296618535)) (lf 14631485651) (lf 3408159) (lf 7896161322331974303790)) (node (node (lf 1482805) (lf 945846089620799524) (lf 1482805) (lf 1482805)) (lf 6241755165) (lf 3416479) (lf 141300398669892)) (node (node (lf 12819226783) (lf 945864781318471750) (lf 12819226783) (lf 12819226783)) (lf 1621357445551554600) (lf 8855193843688383250456) (lf 7231871349203642138632)))) (node (node (node (node (lf 1122313) (lf 10335928460) (lf 1122313) (lf 1122313)) (lf 2105533) (lf 62129722466349) (lf 9298113859841822457880)) (node (node (lf 120409073901723) (lf 108861181182002) (lf 120409073901723) (lf 120409073901723)) (lf 8707854107422429315212) (lf 16980599021) (lf 9298113863140357341214)) (node (node (lf 128105521160357) (lf 7748515298953851863062) (lf 128105521160357) (lf 128105521160357)) (lf 119311441649815) (lf 3522881) (lf 8855401035659521736776)) (node (node (lf 3825655833) (lf 1125991174495977510) (lf 3825655833) (lf 3825655833)) (lf 17114587355) (lf 7822122127965194256400) (lf 10805788722))) (node (node (node (lf 13758603405) (lf 1062939681409040420) (lf 13758603405) (lf 13758603405)) (lf 179226167328839) (lf 8855513644349823500462) (lf 9297915703657241051164)) (node (node (lf 10551960982613844549654) (lf 127556905975912) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 122609439662223) (lf 2105599) (lf 9297978760649094119464)) (node (node (lf 1433647) (lf 129752707727410) (lf 1433647) (lf 1433647)) (lf 16711885015) (lf 3473749) (lf 88520082391048)) (node (node (lf 137451705696443) (lf 127556905664562) (lf 137451705696443) (lf 137451705696443)) (lf 1810649) (lf 9297978747454954586128) (lf 945864784204152902))) (node (node (node (lf 1220629) (lf 1126007668378386500) (lf 1220629) (lf 1220629)) (lf 114912455614601) (lf 9445818464106941382832) (lf 8855337961075482624028)) (node (node (lf 1319057) (lf 81371779710996) (lf 1319057) (lf 1319057)) (lf 16174948557) (lf 3326229) (lf 9298122875837170237480)) (node (node (lf 7583703057) (lf 111061680668708) (lf 7583703057) (lf 7583703057)) (lf 122610245066907) (lf 3375473) (lf 10805674034)) (node (node (lf 4228309023) (lf 111063828709444) (lf 4228309023) (lf 4228309023)) (lf 15906676933) (lf 7822122132363240767512) (lf 909808497716264968))) (node (node (node (lf 100066162573463) (lf 1071938084704993300) (lf 100066162573463) (lf 100066162573463)) (lf 1495254456089575501) (lf 138553767657652) (lf 6715371534432717832222)) (node (node (lf 100067236446375) (lf 84672462635030) (lf 100067236446375) (lf 100067236446375)) (lf 119311307530437) (lf 3178789) (lf 9298239972726016966702)) (node (node (lf 12685058197) (lf 111061814886438) (lf 12685058197) (lf 12685058197)) (lf 16980353243) (lf 3539325) (lf 738678859507204116)) (node (node (lf 516153) (lf 129755929034860) (lf 516153) (lf 516153)) (lf 136904835915945) (lf 7379517368183718068248) (lf 945830694041829384)))) (node (node (node (node (lf 40134926082057) (lf 115458251522130) (lf 40134926082057) (lf 40134926082057)) (lf 9445588753034933305504) (lf 9298240007368016167084) (lf 9298239960631389061144)) (node (node (lf 119859250970779) (lf 9530425394) (lf 119859250970779) (lf 119859250970779)) (lf 12322920488879407095878) (lf 115457138711704186634616894) (lf 9372026940224896368670)) (node (node (lf 8560118005452542083208) (lf 8560235088593331830806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 999917878962176198) (lf 3293509) (lf 8855392031758801862734)) (node (node (lf 12416639145) (lf 1044942872669356082) (lf 12416639145) (lf 12416639145)) (lf 17114587343) (lf 6198817656675055681552) (lf 10805788790))) (node (node (node (lf 113811198828687) (lf 91268861313062) (lf 113811198828687) (lf 113811198828687)) (lf 126457663258823) (lf 62129856946281) (lf 7895990175650529263644)) (node (node (lf 122606218043535) (lf 1044950571801182290) (lf 122606218043535) (lf 122606218043535)) (lf 5436465225) (lf 3350935) (lf 8855337967672552390696)) (node (node (lf 105015105872015) (lf 945863684222763076) (lf 105015105872015) (lf 105015105872015)) (lf 14564368537) (lf 3375457) (lf 88521021915144)) (node (node (lf 8389107741) (lf 137452510462002) (lf 8389107741) (lf 8389107741)) (lf 1777825) (lf 8855337954478412857360) (lf 141304022384758))) (node (node (node (lf 1243039680132481045) (lf 115462278053970) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 128107668906181) (lf 974899) (lf 7896134290838605381660)) (node (node (lf 160532187643941) (lf 7748524305053594992660) (lf 160532187643941) (lf 160532187643941)) (lf 16174948497) (lf 3424537) (lf 9372080988917983051816)) (node (node (lf 11879686313) (lf 909834887874773028) (lf 11879686313) (lf 11879686313)) (lf 120410684874907) (lf 3506545) (lf 130852689379438)) (node (node (lf 8523341855) (lf 8781596042767016542276) (lf 8523341855) (lf 8523341855)) (lf 16040927463) (lf 7379409281792660979736) (lf 675614718815289352))) (node (node (node (lf 117659959279767) (lf 10335928370) (lf 117659959279767) (lf 117659959279767)) (lf 121509793849541) (lf 16712016089) (lf 7895963155152276619294)) (node (node (lf 1384489) (lf 747680004871340054) (lf 1384489) (lf 1384489)) (lf 14295916741) (lf 3162407) (lf 7896161326730020814902)) (node (node (lf 30239992635415) (lf 91267384360998) (lf 30239992635415) (lf 30239992635415)) (lf 16980353229) (lf 3441023) (lf 882794047583322132)) (node (node (lf 1056825) (lf 1044950570190569554) (lf 1056825) (lf 1056825)) (lf 8855486620552901755048) (lf 7527172385566955733016) (lf 7748515291257270468616))))))
set_option maxRecDepth 524288 in
private def p14605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x297a553c39d03da12aa1d6c28107592a961a281ab01252a8e0b48054811f0d140474419883210ac22a44dd89ba020a550c3d301d129fe1ae827094df0f7c223843694db0dd41bd82ec9437102450d420f841e29fa535c20f14d529161078a6e943f083c5364355841e0d520d8c20f03611eae1078a448a7f083c29f47a7841e287a1e1c20f0785087e10f820f8f4e1eac208820e953f09d414d826e946b28d41124a9d856209ca54dc1df094108161c881df0409188631380690bb1174e310806b0ba52a661b0809a94c3130c2744553861a08d228bc10301dd085e25f8552841f085c1078a610a2e06d2514ca2904452a5e08180f0952b1024549c3d507952a462b685408b0310142c0455588121552547c40b051209ba546c2470446150e5178232875b102c13741fd819e0eb42a184c309be01340fe808695170dcc1b44135839e04d23b7c15d08a91db63b6876f07852a261b082ec82b7056c02a479383d2063a3c8c7930f22087a289c56d0a252a1e17882ea950b0f7c1e54a8386c20bba540c0c3009129fe0e48159043d1d6e1f2823e8eb31d6c3ac821e94fb0b5c35c4a7b82c6115253ac3e314e929e644a82490f991f9e12487e694ef0b4411f4a75821a03e2288c511094129ce1f0823e94df0c745118241059e29ba538c2f105d929be12082ef04b20d52536c2ed05d60c4c1aa4209891a122c0f684bc8327091411a4191832608240c84a6b84aa09641aa82ef05da0c6417e83c286ab0d2c1aa83c294d30bfc175411587c604540c480fa94cf082c10c818e94cb103450a4a59887e0fba088c11101f12936128823e94970f84129823e9493040406e4a43824e038251fc24b04691f8e12687e2945702e40204a0f81fa03e405d8383833e063a0d8c1b10366087a0e8c38303a202c2502c1270acd15a60b784748acf041c06e4515829e14522b2c14101f1157620683e50aa9153e220854d880a0eb225bc4b7148515260658a0e8a570cb452644938962124a259c4b5147d11f6259847c8143032c05040a38196028a053c0cb014d127e257849e894312bc250404b819e012a222c4b50889021e0668086810703340414085819a0212248c4b1092112562588494891f12c42474441896a1102287c5490a5513ce2a484f289b7143c26d44d78a1e135a266c50f099914be2ae852e8a6b159429a450d8aca14322a5c5690a9d132e2b484ca8a8b159c2a643ad8a8a0eb22a1c543075915062a083ac816b032405a404d819e013205bc0c9016d145e2088a58858f0b1c52544bd896e292225dc1c30eed12e625a8a2a80ab035c02a40ad81a602b2029c0d700a502be06980ae818f034406340c381a2030a22bc4bd08ad115625e845488a712f42294451897a1142049c0d50125023606a808c811f035404744ad896e12b2240c4bb0901031606880c4895712dc255449b8972126a01dc1cf0075081610283ad0a96145a28cc2050a32145a4e9c0b9008527261f282b90485271e05c809e828f051c4e389d308ca28124e3c46108c6271a0a3c45d08be116c4e441438286082c0a34a638a4a13e2530c4b9096e122a52cc4b9096e296252fc3cf0795297608280f094b70d7c1394a5986c6122252bc5010a3929561af82ee94a702e403f47bf817201223d6ca0b01e51eae3d587bf08be1eb2528c30d046d1eae22d84630f55293e1238222949b032c02d8199010d11ae23583ca949712d40aa83ed088929261cb84ac948f0e7418f4a4585aa0dd41e14443896a110a058c0d30161124e0df849294870e840f984ac8a7f0cd41cd82cf078514b61d6853f016d13461d684d101051396272822489ab135428c852c9483157c269c54909a528f6005817a89d7152427544f587c2098a263c4c709e90b9e173830a814b032c0524539819a28f226fc56509bd145628a8204899f137c2b284ce898b131429c4a3f829e111229fc4ed0a7d134626f85650a85130e26184d08af7155c276c57b09d928f604384dd014d28ee28f822494730f742394a37844e28d628f80de8adf131c26a455b8446139628f80dc89bb13942b784dc880b130c2ad4403880a0f142014509898e1422519c23514630894517c51b0a4528b60658371037e12542ba84c509d6029a515c157059611122b6c56f0ad928a629084fd01c114f628380f08a3f13ec270c53d0a3d10ee26384e0887310ec1e48438944f0f941214a258172026a264c4ff0ace1322511c31d0485288625b839f0785287e06981c503c2087a3bcc2eb06cd1dde0ac813488b312f416d84588d7312f422c45638ef21ddc10f45138a260812288c5110409152e263854a898313042b146a38d720774351403b81a60e0401d80ae8a8f13142a383ac8a2314442bcc57b0af11d4e1f483ca8ea31024210415f8ea61d4410f40e382be07240718130943b0f8c1e54a1b879a0f2a3bec33b05aa08a4131477b8ef61df410f4a1983c206d250bc2ff05d928561ed83ca812303540484a0f837e283a509c30105d9284620683ca894712bc2514a0f89620dc410280a70a2628362b784e48aab0f741e545318aae140e2bd853089b3140c2aa84d88a4f14f4293450789ee13fa25fc4bf0a0d282e2838237097e14a23ddc31d00fd13f625f84fc8a17142c27bc56709ed146e2b3851a8f4f1eec22f87a68a4b15a42924a09863a0bba280c5690a01) (q (ReplayFast.packedGroup 6 0x11020dcc1570596153a0cdc40b051209c20afc79f08be1e5a0a8c391153502be1bc80ae826712ac55484ac824b058402a411986060c1c1e140f5944e2ad43ad40db84820b3c12140d784e20b3413940d58812125c24640b586ea0a52053c24d020e159c1f780a58a9613e2051c42f05a2115a050c3b10766090c27a823c81070b3453682ef155a0bb203bc40f04e5017e1d6839504e1017608683fe807b00f422e84650f51016606b80d10562010a01ec05d00be0164005803c80b3086c10a821d041a1d641af874e807b0efc10a83c1043a003401e81330512102c35c800104c2016403b879906be1eca03bc07706be1edc124874680ef1e6c124873e807b035c06880d3007a0994021405f80ba1dc41af876680bb03443ce80d30f722a643de84630f49016606b80d101a603540af849d00160024000805d0b2a162402f805b00b216ec2d9846908da11bc2e085c303360cc40df837100ee0b9c04d80a50f321cfc3ca84e708561304083847c80ef035c06885a101aa162406985950436085410e820d00f216f403587890e7a1e3c21580ff020e04043c88ab10f15017e06b80d100ba168406a858901a6165424e800902be083402f80a105ce01dc2dd836d065a028c04180b70eea0e4404c843d0b89020e27784f1141a137c05381fb0105028e0fa81f709ba029a050c0d101a609da03bc0d301ae01742ca815f093a002402f82e70b760db410d8215041a0874005856300021cec03b81010ef603fc083878507c603e406885a10146138c2768765028212f42e2839103be02d203bc0d701a2168406a858900d216d410d821d0b4a046407a812480bf035c06885a101aa162403c85bd00d61dca02ec49d00020024005815f0436085410e820d00ba1cec3bf856300be006403b80db07520db451a84e5037205440258a610141036e24e800b0012000402e805f00ee034406980db04ef026c3ba40778e76006410d80d101a6087406a86230c5e046413b80f500ee1914034877281b71274004800100ba1cec02f80190016057c06d427781ae0344092c0410ec9036e3bf821504360874106856301ae034406987650146010c274852f01b6156c092803d04ca1e0206dc0d701a6085410e8275058a00f4099841504ed017e069849d0012017406887750136017c1af878080bf034c068849d001201743ba8099013603542ea815f077e0ed41dd830b0c060db405184eb0aea036c02f836481b7120c2428609037e124202fc05d01a61274004878301a21dd404d836308c21e1a02ec49d0012002c0af83bf076a035c06883c1077603542f5805d0c161db43cc864300861e3c3d8835f05621ecc3d78321061e181202ec0d50bd6034c2ea815f093a0024005821b042a01743ca85f501a2034c04d83bf07760c2c1af87a080bb17ac24e80010012002c02e80db044a148426b805f02e21d0a06dc0d501a61ab42ea405d81aa17ac06985d5093a0024005821b042a0174112851d0a42132c26b802100be054c0dc80db0be600e42ff836f058a0294530804a8d5b086c10a805c8c87035406985d50436034410a807905ce17d6301805d80ba05ec2fa460b81a2034c04d87988bd7057c2f587a308be1ed22f5c49d01ae034c0058009000217ac305805900b6089429084fd01c2049401e86430032035c06880d30e72010c39f874504ca026a305c49d001600240008643003217ac10d80d3042a182c3a146438bd6086c06880d3042a087406a842b0c4618bc08c86ad01ea01dc322806902f6034c32181710f191ab606980d10bd6086c06b821500821dac305c17b02e2190a2f5c21b01ae0344069821d01aa1d0404080190f1201dc2f5860b0c5d17ae06a80d10e8202043c480770032086c06b821d00b217ac356860b823203d402087688bd7086c10a817a893b1d5c22f87608857016c02c8a3485cf0efc1dd82e682bf086c06b80d101a6087406a8013000e0034008874b0e6e057c2ca85d5010200643a6862f0bd601da0afc007001a1cdc106821d04360854009815f093a03fc080842b0ea91276003800d0e6e00443a580130436035c0688215043a035424e808100b21d3403b817b0d5a17ae08c80f500821d2224ec00d0022004c568442b801a083410e821b042a004c0af8011076a0f0406a85eb020e1d741f183d107fe03e45678761079610ac3af8455095a1024305849d0ec52b463a5820d043a086c10a815f01aa05ec3ab81710be92b3e3a5821b01ae085402c801902f616ca2f5c74b0436085406a85eb00b205ec35640fb834203ea566c1a5033a03ea565c3cd15092b260ab82cb0885133e267804c954f076c05b4a7786760ccc12046b9856209ba21cc243086e10e42068aa688b3116453b86b88acb0f9c2b24ac787c60ffa562c40f056a09ba228c2d108a103160f983a101892b0e1bb849a81cb039407c4ac1893611da55fc3e3021a068c07d443d872e121c2554435886a10f40ae86b8957b08fc1218ab587262ad21c0c38101612aee1f3814101f9267e4d58249133d0a5e08683e301f50a4e14b83b9052513362668520957309241114aaf810200821f8caaf07e12ade1ae82ee956b0cd43d54ab3821a2ac61f18400955f149c2a844db87d208fa210c3c9078a108420f82d708ad08de039823709b614a2556c33307370e6c1e14aab866e1202554c40d07be) (ReplayFast.packedGroup 6 0x87a052c107014a2812169c2d3074d0f361ef83cd07fd15ee2bd80b6849b267c125824d13311ef608087d48ab7156c46f44f789ee03c2070ca3b01c11ee6231886e8f6f007402647b588ca21123d9c15700991ec61ca80a08f5f0fa416880db072a0f0a0d0c07900fe0cfc0d047ab817201e23d4c09b038a06da089c3e11446282418e833107820e5422480db069a0f0a039c17f01e61364039410f821e044c10f444985d6112417747a588220162077ca0b01dd1e160e0821e807b00f43c2439b807a0e6a1bcc03d06f1067601e819c851f00f414742e9807a0ba22eac03d0ba90d3e01e834e875300f41d4427d807a09f207ac03d01e904be01e812e823300f408c4083807a020a107c03d041d1e8e01e8a6a866300f419847a1807a287a1aac03d06a906c601e81b08f3f00f43d5453f807a14fa20cc03d14410f0e01e83c2843f00f410f436f807a0f14121839501b60bac20c836e8f3b09e41374125806a04923cdc07903430684049415f83d2011a01ec03d02bd188631086488f330024148447387e61202115c3d508e5034e27d8a4881a308ac176403d81a2034c01e809a8f2f10243aa4795807204c22c6c01f0b19160621e81b48887043c09d80f887572b0c143849a874f059402a424f80f6030a100c231049d07e61d5820103f20e9c21284430b0212823c8c3c5079210723c7c20b031d1e3616c8290850f0bf4176419d833a0a1a305c13901dd132652e81050992182a3c5c3e107950e6e1df839a86d30dd413283688f130dd41b4478787b2107a3c2c1e902ba087a183c10d07a603a41838a7488ef11dc23883410f07069c240437987920de4138439b86660e6a3c0c3e114bd11561ea845480c300dc030838083f7033c0fd41b9896a06e21d4c4110751053e160814e80bf102c02f43c187c20f02151c40f054500b61f482150aca00b422cc16708b11dfe20483d50ea51dee0e181b48eeb125c244477394ae08723b8c10301b91db616d8a7a8ea30b6c19a82608b6b0f8c2088a5e8a9f0ac41214473892e1d4222ac41108e5111e20885b4887b10442a7440188ca10f2190c40102ce1152153c1410641098e24b841c805b0ae44e48abb028200b411f8335054e098a210c49701aa122c210820b09790ffe22383fe88e7125c239476983e612b2239c47708e60efc3b44755892e1d5406a476b892e11da3b4c33d0615037629e80dc8be717cc4bb45b38b6625e22c2c45f08ca263a2b4c4650b6511ee23d8568898f104413944a3894602dc26385848ecf117c40747658e7226d23b1c45f12491d86231891c8ebf1cfc3aec45f0eb3118c4a64757937e116c4de475589121d3e0f384ac8e9b0dfc14c42158572050410a8aba8e9711dc2388749834e2aaa1a7c411069d03d620780f48e8f117c23188f28e8b256c22d895c8e87244422d89128e83260422d897e8e7f24ec22d893c8e7b117c4f7473b88be246a39cc45f13e51cde4ab86ad88be25aa321c45f12cd188e22f888e851f0a34147460b849a2aba2ffc45f132902960528a5885d30f0c1aa82fd05d117d608385448be7117c4c645eb88be23922eac2b705520f0a2e2c45f140117061b1819a8b6b0d8c13845b388ba25fa2b1c45d1379110623284408ac3117444f444188ba24ea21ec45d13610d3e21e8359069e11022adc45d11c100b615c81410aca0114016823e887b09cc21e827080b31ae41588059157a09ca285c10501dd13fe14d8a5089d713ac08184f789fe13dc2a24509879e219221dc43b0aed042608485090ac1060e1888183046d05b6285816c8a9f0d8c139454d88be27922a5c45f0fe115160b880de8a87117c4a3452f849213a2290c9590a37117c4b744f588be2782278c2470a5214841198a9f149d13be17c82e889d705fc54b419f81fa067c07c44e98a862ae2090c0f901fa067c09044e788be118c4b944e588ca138e22e89a289bb119426bc45d12b5133622f88b289970934083855a898305c4521449d88c6232224ac49508be118c46644959142116c44f44939136117c462449188c6231a230c45d08ca227a19cc46108ca2282046c33901190bce21f8127014d008617981070102093410e84cd0041121622e896683df07bc061447d85e6091c1128a2f08f9105e12384f70a36151406e8a4f082e0fba23ec30f046911b6199830a851f0a3c1e14449872a2a2a220c27d07860a84137443d855a09f221cc24d020e28d2102c0c9040910ae1de8322815b0254056428783c2087a13ec27d050d0e0e07e838301f110661e28418815b07140564419862629dc175439b84e6035c1cd440783c603f2153c2a708920852157c31304b20b12097c12f0256087a07ac2af04e603d413743c184b20c5c12043bf86e60dec13843bb848e08d2151c2a304fa09ba1dac31505d50ea61ae82e706f3020c139436f86e60f0a143c28707850816257820483f712d40fd41b9819e06e21b2c1e1031d0cc61f08a44842b0f9421c414f829e085202fc28100bd077e2588a2c823f0b2c0ef411d823e086408e4321880e29ba183c15908310c0e1e98ab285cf104453f42df86e2124a168c3e904850b161f48240852b0b7c551408f8356023a13bc1e708790876126822484370f740ba80e8842b109c221420d86e212520fdc2cb0a9a12e20fbc407152507d62038aca80ef0ad403b41df82ae))) (q (q (ReplayFast.packedGroup 6 0x129c254835102960ef4226848082970adc22b40978812125c245877506ea0e6404b836682370dd41c983c2815f1dd406a84a90f0901b631085d300de01b42e840ad87aa125c23880af0eea1dac204848b038202b40d3833302360496008801302f5046e115837508120f5424b841f05ae0a441b18465105102be115840907aa125c20f82d708e21dac0578375072e0f0c23f8277079502be115840907aa125c20f82d7034e03540f381c1043e113c225875507620862056c3d508120f2c20483d5092e107c23883f3015a123413b848a815b0f5424b84710812107c1f981ab015a0c3408d82eb0ed605e40e083d5092e11c4204841f07e608ac16b81a702de1054241814b0416079c0d981e508ae028c3ba83e709020dd41d88367051202bc0f0830d00fa049448588fd123e24843bb890282971dac0e083d5092e11c4204841f07e608ac0d3821f089605dc16b81b500221082092c3250682059a08dc22b0ed60f5424b84710812107c1c881c107e602b418681a702f6046c1a280130296112c21783e707ca087c0ce81b103ca01f4092416782ce01bc03685e10bbe17440a885e482cf174c0b3838b00d6179c2fb85f90bf612bc15f867682cf1a1c342868b02a30e1c15f84b10ced04961d8830d0016001409281ef05d62314413831113aa26a44c389ed100a23342ad414b86ea0b5c005829106c61e6208dc76b07aa125c2388409083e0fcc3c140ad845610241ea8497083e0b5c238876b034e046c1c88375015a0f0c1cb848b038211cc0a540ad845610241ea8497083e0b5c238876b08fe02b410981c108ae122c21683ca815b1dac1ea849708e2102420f811b0722069c056814b8aaa05ea056c3d5092e11c419b8341068a11fc192822b06ea102420f82d70ed6069c20a848304ee122c0568167043e028c0ce83a708ae079421181510e4e1ca437086ef0e22184c331871d0dfe1a4c0df814b06e206ea0a8c51102a205a4335866d0caa176431d863f0cbe192431381bd029606ee15f8197040905a6065805b0c0a187430d860f095e123c2a3857482cf05240b3815d02d210c428881dd0e321b8c30d86d70cd6066400f81bb00b614e20eec4b1091e15c42b985770a6a130c17a84a50bb218ec31a863f019a06f40cc851903ba19b2252c05b0c0a163c2f682c90f6d10c639384a50e521b8436686ef0c26198c25881bd0332077428982de8723069c204877501aa079c0e0821f089e112c0bbc48107621d5208dc11b064a247208dc9250ed605e40bb8057045610241ea8497083e0b5c23881a7082a120c49d8375078611fc1a2833700220bac1e58277091610841b387990512108c1f3844b086202bc08d821f03a607941c881510a230db41b5866a82a3054417a43918dde178c39386930e521b3430986e1029a06f41c881990a21054629984c50af215d4247869902a21cca3ccc457041606d2210c37506c61e6213bc40907aa125c20f8277085a108249dc76b02ee10241ea8497083e11c40d3877501aa079c10f844b095924961d8891d88120f5424b841f08e21dac0d38473079523ce0e08a189003163440081030fdd2386124823491bf091c52c48cd82fe1322464c3e901f10cce0048a3c818f0d7c13682ad05420bb417780c706660df41e148c7830203c22fec2d504c30d0413041ef808607bc02245e78bfa01bc2f347ed85921502355c6470cc611e433345e3819203342f144a5819e032c2cb440783c2101a10cc4a50902086422b420783b6081a08dc16702351a8e0a68019009916363f68961020a2542288c4af0a210e261c383890d9506ae1a281ab0901075635181d903aa1aaa127ca53049d072e0e5858d0b75072e00e80190c0501860e5806085530aa4128823c8f3b09e41e1476b87aa1daa3bac4090ee90466150879c80bf017c08c82a507590bee18c82fb078522ce1238a31077522861e38474913f0f1423a47c7859e0b7402140d187b60bfc068822c816328944e381c501611f063e3845f0f81223e232845d0ff121be23287f28f7f11943e644ff8f7e13fc52947f185de090e175824301b60e541b98a77078506760e0819c8fcf0e5416683c28fc70f4c50e4381813e026c0e283808fab060452e47b380820b4c024478d8f1a091c3f3478d8fc625023bbc103030214f629e80de818f026c063809c8af70c3454382248a6309d422342338a4e13841198a9f044510a61af842905dd0dbe18e836e89a3118c22f89e68947246c18e89e886030c045444429878e0d7c1cd82ec86df0dbc177432f86ba0bb2061c1f30185061e0ca80ed030d0a7e066836d00b61342084c2c7003a0fb40844207872210a4251414f829e076c2bd41d78582109c0a78531053d02160eb838f016d006e00d8197065e02120acc77702b2081c0a2478783e212aa267c2fb05d9080e080818109ed07fe5648a410f6507f60fe81ff0406021e26780868d670c04175420d837e08322a3c38d057e151a33bc0cb06e22a4416f42b788fe0f0a050c261056e0282161c0c905860a561c7852c824b0ef41db80330f1a049414c8295002a102c3c343a183560d1404840c783ca031a061c3a1018517a61bd82d50785177616c812480d3177403485ed00de17a2034c06900d61aca2eec67f0bba01b433b4515896a14523d9c2cb0f650ffe18c8a09073201e21d3c1c103c6) (ReplayFast.packedGroup 6 0xc9c00e8200818b0b04213829c818712341cb848a80d30b04222405b88120f541fb83ca807707d4061401f859a1f9c20c877480370f5424b8471003211fc1f58409083a1dac05681c9034e1054241801f07961e2c0fa83e307ea021c061803b09161dd4035809502360e4c15e82d90646019c02d807503ca087c0a4801b00d21b4436f86c10d6e18dc2f884af0656065c364838d053d01a60f8820d0c65006e2b8857309be101422286bf0bde16ac00d86b480770fac20a8483096e059c1ce8a4707860c8c54482bd05b2019c01d805b80b60e8c03485590ada123c364838f0d0501a6034838f0b4e12e436340698d0212cc33a405b80b618c435d85a70d8e1b0c3648371065607ea02dc06900b61b6c354814f0d0501a633e86a7029e1b3a02dc0c503e206cc2b5832b09da19e455386a4803f00641ea849708e2102400f83f50795007e00f84970ed610241ea8471034e006456383cd010e0fac20e80ad082a120c04b805b057a0b640348167018a0324362867f0d7a1b3436b838f019903260648387071619ea064c0c904261b2436d86c10d5208c40eb40c98d6219f435386c302d21b3a062c0c9019e167a034c05b057a01a400c83cd07aa025c24b876b081211c40d38ac7010e0fac20e80ad082a120c245806b012a0754071838904320314258811f08f218b435782050d61047e15b86d281c71b1436c86bd0d9a1b5c36a81f9071a033619581b280b700641e683d5012e016c034849708121074061876b08e2069c563808708fe02b420a848307860e141cb835b091600ec03581d504320a4401a804708be2262062c6df08f21ada02dc4970ed610241ea8471034e006456383cd010e107405680070022177402d406980320f341ea8097092e102420e80c30ed611c40d38ac7010e02b43ba80d50eaa079c1d980af025e058414880070022016e552806900b5030e2048176812f125c20483d5083a12dc1758096810f08240f0818c80b7007c1ea8497081202b4238876b034e01f402d848b00d6011c43e406b83c6083a02dc76b07aa125c23881a7015a059c023807d10fa007e00c83d5092e11c423f8409083a1dac05681c904f60a1421e83c306b21dd406a84a90369006624b840907aa10743b580ad039211c40d38415090612040d5874908ee0ef41d88325029a059c0ab81bf05122adc21e803b00d60064071811f08461da4256804703da01f40348878803300ec07f802f0032030c066801f010e03140cc8151070e0afc0d9805b0b9d054633081510e45016e0668387036619bc1b6805b03f90666334873102a314ac21d82de818b1724332872b0e4a1c7c16484b10189021e00f8086818703fc01782650592030c2eb86150c2e184c30684b5018b0e1c33b40c38592033c061861f0c32054430840c3803a021e1f6881108ba202a00cc03b0032099430186090c0a181c30080cf037101ae0b08053043e07cc0244019819a00ec03582d700320f2c1f3876880d7033401d82d7003207cc06180c5031a093a00cc0190e2616ec388870b0e2a1b9c34684b506e201aa00cc36d00b600642df87170e361c34374868f096201ae0ed806b0585006625a80190b5e16e42d082c103b616f4066838700d614b200cc15503320064165808685af165432b86510caa196432981b9859605461c38212823f0c4408f85a50d821af435f86bb06e206e208fc15105ae0b24258820d0cee15cc202811f0daa0e1c36341518b52169c0a885ac862318c431785930c6618d431b8387057e033c0d942d78da21b5c36486db06da06e61c381b884cb163c2c3858b0b1205442c8415787aa125c3b58471034e1204204841d02ae123413281bf8ed602b40e483d5092e11c40d38125066607720abc14d07aa125c238876b034e12041d881e7095a10cc0fb414d8ed60f5424b8471034e02b4204841d0902122c0ab81bf029909de32284790cb505363b583d5092e11c40d380ad081210743a48481076e0ec43ba8157029a07240738130837f082c3bd41578eea125c204848b0ed602b40e483d508e2069c1b181b1024a04ac0ee4095812a00ea0a6c2890ef102de19381f10ad615e4276849f029a055c03780b682af12c4315869f04ee1a420a6c4b10dfa193c13b8708811f07240d3821f03a6023c033814d03e215ac2bc84ed093e02dc34d414d8dea1a6439982070e41023e0e4808f02f21e52084c1570211012e0f881df0ae618fc2cc865509860534164804a832b07240d3821f03a6061c16b86930e4e1c9437f8663019212c41068155032a06fc289418786220654194849f0cce1bcc397872d037e061c28680cb0a290ca62be857f0ada14340c3863d05be1bc2188c7050d121b9410386f885af07240d3821f03a6019c047805702f204c401a82d70c8e077c38142d780de06542d186250d2e1a540ab854884330b5c36686b10cfa01bc10c42d7856e127c2be85830ada13cc0f886d70d6e1a0c364806f01090ade36c86df0d961b7431c8327096209de160867684331b4c33e86a7040e1b0a109c32703650816195867683e30dac24741b389620dac0d941dd876e0ef414841c182c6115a0dec37506ce0ecc14841bb839204b40bd41b38a8215b4247419d819e0ca43f64177875e0dd43aa416980de053a0b3c1f1041d04260ca80ed0211052e204849702c606c410f848d0916)) (q (ReplayFast.packedGroup 6 0x46608c807504d5007e00f886682af09540aac075078629b413640c78562031a0a9c1ef006a08fa0a8c3db0e960ddc50b40ed8a16085c076414f84a208b41668a4c829b2804501843f13fd052e12980d0829307bc02a815b04162a02098c27f0f3904be11682cf04dd04a635c83751539038e1e1835506360bba036c3e905d601b417740db87c2036c0718240820f0d7c1bc40f39002163407981071305047e1fc8458821f17144e1407586a601d2084c28504f60f0a082c4350f0e12ac21b820b14f903ee0c284c881e704042c640ed820a0fba06fc10101bd021e043846509e9038e12c83c280d701ac5318a3e819f041c12583f1147d033622f886c8197074404e40c988be2122062c30d0325030e1448ac48183043c07c40b785660f0a057c411142902b60d480fa814303f40cf878f0241025e22f8942812b0574229408f88be275a043c4e3133902160c0807080fb0c841fd403b8076224203ac349078501c6080853c80df01c426c80f280d3014c114806880db0dcc53b87ae80d7041c06f40698766028202ec3e300b901861ca836880b70ae43ad405786ea1f9a029c33b0bd1013619b83c280970b640ad404788be20fa01dc139115500d619a82dd0785006e02182bb003500be15a843c803f049c41a401b85560f0a00cc49707aa102423880ad0032058c00d83cb07e6028a00dc76b015a00640b183d5092e11c40d381c9043e00bc0f3877502962a541f984810e920edc1d8801b003d00be20483d5092e122c25383cb07e6115c1de8480803707240bc82eb02622a3c1b34019892e1dac20483d508e200640fa841d08fe006c061848d091612f410580ad03920a3c0178179026100be0e481a7003d006e3b583d5092e11c40d380ad0036015c0e4801f81ce05ea00ec39d0e9d006e00c81f5081200bc00d8775073a1d5200dc02f07aa125c238876b034e02b40e48409083a006423f803b003e01ac01a83cb07c607d404383f50f16016c00d83eb082a120c08d8393090e025415e831f06460b8c5448067003a012c071806106da011c03a804d05ea14ec29b856f080a014c2e786f70d46187a026c32d06561822023c0470099018638a872b0e06172c08486f0809b032c1b6804d02aa01a42af84c505ea0cac37580cf0b85013634e871b0dee1cd40ed832b095e0a52025c067082a0dc416f856b0ae215cc2768535080a012c029804d05ea0e9419586e9154e1a3a026c71f0d2a0214380404b83ca1dea00ec067009601d40f2821f02920134330866f0ce2195c2cd86650bb60e34195801d06d607f2026c4450aae157c2ac857909a615b402681f100c2038a026c59703960132030c6730c9a07641c684250941012e023804b00c2038c2ce866f019e1902030c48f03e20e8c332865d0c7a053c312404b8ad615cc27684050096014e0aa84448097198432580850c5100be1ea849708e21dac0d380ad0392102420e801908fe00ec00f806b006a0f2c1f181f5010e0fac20a848300de00bc15e83b304f60a343aa8487012a012c02986ab03e215cc20287790362052422286710c9611e43344053892e10241ea841d08e2006423f803b003e1dac0d380ad039201ac01a806f082a077a025c49708120f5420e8471003211fc01d801f0ed6069c05681c9006a07d404b8047104100be1ea849708e21dac0d380ad0392102420e801908fe00ec00f806b006a01bc1e583e303ea021c1fa805b0036105424183c3070a014c030839706b202540368007005e0a44097812b03a601f40ca80b7009501f60ef84b100f901b6056849708120f5420e8061012a006401d847108fe0f0c1ac839700a60e143b581a70392007c035803500de12c41e583e303ea021c1fa805b0036105424180af00220a44097812b03be074c036880700fb1aac0f8836b009615cc2b68277080a0b1c0ce859a80db01b4033807d0182061c05b808e8183077c35581f1009615cc13b8405058e00742cd406d83be011c1d0806d10f902be056849708120f5420e8061003200ec238847f07860d641ad83550ed6069c0e481bb024a06f2030c49708120f5420e8471003211fc01d801f0ed6069c05681c900d600d41e1805300de0f2c1f181f5010e016c00d84150eea02bc254812b02520314148800700220184552807f0182077c03640c5892e10241ea841d08e2006423f803b003e1dac05681c90b01030646887bd119d014e0fa84b707321dd201ac2d902c200d402983c3043e0304024406f8ed60f5424b8471034e02b4035840900320f2c1f181f5010e0fd420e847f0076007c02d801b082a038c03783c3070a0312037c415092e10241ea841d08e2006423f803b003e1dac056805b00360f2c1fa81a707c607d4043806b01c61e2c1f582bd076609ec3aa8097090e011c06487310dee1c1c34e873500de11e410340c982aa0334222855f0a1e0324067c427019e07fc449817902022232071c70f0df61bb42e381090e45031600c83d5092e11c420483cb07ea107423f803b003e016c00d83eb018a1c6c2e787310e560cac15f801d02a6080426a804c818b125c3b5840907aa11c40d3801907960f8c0fa808707ea1e2c20e847f0076007c02d801b07d6105406280cc819f109c43b40cd8b8617342db85b1046203b42138988818b0554034855f0a1e155c28182c1018a032637886f50dd6) (ReplayFast.packedGroup 6 0xd341434113909e116c42640fb8ff6116c3fc40ed9346116c4d24083827203b2031c20b08ca082c28d80318106018c01081330061018e11981e500c6044c00482270439018e11980fb00c600844698301012d044e07d8231006103ee031802103ca060c018810308be151427c891b13e6140429284f70a2e05f409b809709fe128c5414063806205fc3b884eb03060084091809700c62a2417880fb0602209207dc00100121f5c10a81bd11b1018e12088e28063044c0188021042e2114004800d11aa266c07d89bc806307640418021041600c4486809706c22a0c544830d05e222cc50b89068063082c0ec81e50042044c081809706c22a0c544830d00c600c2113c361151202c603180b08427210c00087f283bf28241a5831d0552077a0dac9b51212269c0da89ba83b3060c0108097136a242410989a68227008404189b681df00240f640df900e00044304083843a08cc180808280c7018c512408587c20c640ec4083843a08cc1b08a17043a08cc0f2802115062a24178830d06c203bc1138085022605c404187fd020213dc018817f1229020e18680df0105044e46c81e70fad02162f58171150602140bf80710105021608980850945089e54482f115060c344cd87f50442079c4d340ef8002089c4224031817228940588031008203bc02140b1944a0df405842338466082c01084650483002442f42338466060c10587670042238c0b8808513e508fe1bd830a84670084119800110bd08ce00087b4846300842f542298a9a2682113c45f10c107c629384e103e22382110c3e103661e8c0cb401d89120074246421d8042025a10cc00d1089085e3fa800110890856471820d85fe2a220f2c1e50419084e18e8a82841f0d8454180d581aa00743ba420d80422262105c0210ac626d2103c5611135081623288b483fb118424941f1861a2a1c0e841e5804200ba0efc2f701c5044e40181130fb906e60d082ea829f0f840a7418388ca00842b1416b87ae08b20a1c3d1045904ce22f89f481e7117c4fc408388be201a01cc899005f117c45d402187520084017851b005e00844ac402f804200bc01c80f302660d8c22380330b820a0c21e808304ea0ac414d80010286277448b87ff024e05fc08080dc82871cf42978766826704cc0798363087a111c041802f056200e4010885910a6004413f820505360e040598827030621a2099c0f306c610f4223808304ea00bc158829b004204cc42c8a8d10c904ce11080f306c604cc22340f3875200e40108542807300bc0108039087a111c1b1808301e62674141884681e70d8c21e844701060ac44d48275053614bc045c7f700770004423403987520084499402f8752124c010c1f1088210f42238363053609d41418021007600e401780330116254c4b181fd11f1022e00084650a5e1faa01dc021088210f4103803988ca2224010c1f10882111c141802109ca111c13a843d053614bc000888e804307c42208021087a0ac401785c1000211944d687f3135e049c1054033806e2892010c1f10882111c14180330042119444a40218822079400080090f021efc232887b10ea008444e403383e2110422382830b8203ac000820d023a00cc45180f301ea050c01d80390d42049c4544033841a0004223827506c6170421e80eb03be03d41a783170286114401c8033006e05ac04e81b1011601ec0be81a3041e147428081b90f7d077e43788b103be22ba107c223044e09141788346841b07941e0834e8417040452485070c15081e1588484840b004405841fd827207f2100c30f046d04ce208813314bd07fe27e84f083fb05fc18787ac83f7096c3cf41f9849208ca0fbc4d712b103be14d813701dd028e1448a8f01462a520fac3a910a507ce09588468193032443541f188ca07b622e884c83cf238451781d083cb119444b41e388be216a02fc05f003104ae22f88688147125c11587910256028a0f0c35d03c2104413980d704760ab417441e1862613ba099c41101ae09cc1ef8181034e0a642468489075e079c09941df824e132a0edc7e5000220b2088c13b0221047e02d8215023e15920ecc3c304aa065a0ebc463110d052e0a587e883ab1fa423187e08297000441840d185fe0344534822d07261e22030c25307a20bfc0a58a4b00c208b20a7c3d105fe053c3d041c9839229a20cbc1970481074e3f08001105106ee18e81ba83a3092411240cf87c604341fe8751060501ae067847b00d5072e1788a3281bf238453180de83930c6418983db05fe05440a783c2837f1dcc52e41bd843a295c2854197832e08fa0ddc2431411025e04b89308373040407841b5863a27220d9c34b050d06ae495845b125106a61868a68834f09c406b874c809b0e4c026419d8f52027a0ccc4630fa5065e18985d4832b04e44fc419385da0e6c177418787ce07da0c0c775073e1e5a0bdc257078505a612882a102d105e61ed82ff14d214fc116417784ba08b205bc2a5016d05a613783c9047d031e1af826d1412031a0b3c349099d05760ae86b880ff1e6c03f4081900e020447241638262120410881a7158104c644f813108e100960b282d90066009402a40ed887e03b20b0ca9d02bb0f242a7415b918210fc45f4131839a126a08cc11906260a8417d807505d9046618c8313026204641e48a4d06320c4c098807504d9)))) (q (q (q (ReplayFast.packedGroup 6 0x20e00a801703a60116221841106c6020c04480bb033e03040d88045091901f605c8a0e80d300940038069028e01f4232840100be0f8c22e89cf1396274404f87f880fb02bc0a34043808602e403e404381fa0e0c0f5807c806b03f40cf836500690106021819d01ae04fc02040cb9386032c4e040a18aca0f9c0a081210142059451540f3848e0292049c3e3022100961f3802480ab024c02a8272804b0ad40a080251589032e05287f6813f092c0524055817600fc1c14045838e032a012c045004a03e2020c04105a6015453380f68127027c1c0809b04e207141e48407036d012e04f87a7013501263c6822280870124021804b04d9009e1a180270125038e00e864281b70fa450a408f86be064a019c033011d035617c83b4818f092405fc2ef01620bb204ac0950e6d02de5418a8901630c340e54095812a0212055c4e70e8900ce1af80331449025604a845b08c6256a04ac3a90415023e1af808d81620bb2019c033015629541368315016d022621e803f0105021626e85208107111c1b18380810310f4223829b04ea14ba03ec7b301f101ce22383630065015e16c805713a501a6034807312ad01e61f18a1a80e701a4356406f816e131a034c06900de119428d406f8752016c0d5406d87b60ef412f847f00f901a6006883280cf0a040b381790759016e1af8a1680b3255c4a780210e89014e20580b7021209ba01ac9c7031d00ae0188146805300740a340238b0a25e200ec01d063a00bc01180290562057411e806905d500a600e831d14d2014c011c035005e007418e8029004600aa01ac01d063a00bc158816102c60572015c03514120bac2248a8b047a02fc1ff87bb011200ac0af818c804702e43d58a530112008c0c681e9008100a600e831d058a0b440178029004e232401f807880a700d400e831d005e282435982eb04622a2c05c81a0806b00bc00e831d05d6077c17882ef069606ec1e4806d00de0cc44e4836f00ce0b8c11782f901c6175411e824504ae0b6c16a8263006a25dc4db87f51372020c0da4035811e089428e845f0a0227d44c68807032a142a016c45f107100760168035003a26f401680350442099200ec45f003a00b41f08053010a1d62029c0350062099c4b5401d805a007422f898d006b00bc06d83e10562153c539831902ad00b601a8053005a03d44de402d803a014c016805901ea099202cc19100b100d6040802f00a6272418c830d00b60ae400e81d9005a048c01a8045008604dc05980728103014c01789c90632016c15c801d032206cc01a805903dd01ce03981e480b30f945088a8908ce1034544836107ca284401789c90632016c15c855d02460c04235846f02f600d4046848d023a01140d6813d0361014e0298059041a054202cc053012e00bc15881690232001c0b0800d06a60522029c01d00a6020448788ff122204e447a845b122624344838a8900b20bc40de87da8103014c0168095010226f4040899b030a09940408a8900b20bc44db81bf0fe90256016801d00a602044bb402d805a025a029c0530ec6014c00e809508be241409c89191246118c4938a8900b20bc40de87de812b014c22f88f680a7014c04a808101e5025601680f280df00bc158835d098d014e00e805300de094c040c123005e041c1af80c702f6065c3be82ec80df2a0c180805907520c3422f898d02fe04e4040806e80a701843ae402d80a600b2030c3a9012d0166091817b020e00bc0008a8306c20c4c18c823b047203541e1829300a2011404a82e080a70f2401782b1153a04a413781e106a607bc16c807506260be411e825b068205245478130805b00bc15880590a9e0f1c18c815306920bf40fd826c803b0fa400e802d029e0182016c21d003b00bc016801d05720a9c08f401d805a007402981551375014e0168155003a03ca016c3e9005e00b415880590a9e097426d83c70632054c1a4805304d900b6017802d003a26ec00e802f005a03ca030c08500c1055615783e9005e0ac42a78255063205520c7c18f0176027a00ec1c904ba09044de8241003a072422d825d137d0216042802e8483072422f801d08c609744fd417b82f61fc20e4c75f003b08841f481c904420904211801d04d6002c422426b8efe108c00e899b136e108c00e8957137210fc09380a7042d09061208221844200ba120c45f08460074120826780162182120c45f084600744fa82410efe108c00e896b13ee10fc09380a701bd05ee18c8313005e05ec0cb4241884600744eb405380a607ee1bf874a82c708f41a981fa815b07943a14091815a02420a8c3db03920bfc534815106260c6411c83c30482058a132c45b08be26fa12ac2a104aa136a017c02f04ca2262017c02f04cb0ea424a425d8852031c1af806d0ea60bb418c826700a6136a12cc75704a7118c22f89fa84a3118c45e401d86ba10441f48ab7065e11ac00e424f91f600c4480424388be205206dc3b707620c4c06d4241851608b2119c00b1095033e00280ce81a30f6c0684131878a04c20a8c2ff02a104be13c812e80d30cec034423187261ec208fc3e9023d01761e9805c82d309e40b4403181b200c2042c1230fe20c4c042421d87d2072210ac45f1321060e10a81831301085623187408417257422f897283cb118c22f892683b3118c0c1c45f132d04ce23189928247) (ReplayFast.packedGroup 6 0x4417f83db002e01ac2948053035228fa050c0070052090c01b84bf0202231c438406b809201ac4788a0712e2080c409406b897e0bac186824300921f5403589728133007422f898a811b042c56680e880730ea401c4059848e02fa029c9cd0406281a010c049004100ae231802980b200c4014802a806f012404a402b8056014c018803680a700ac024895480570164015808d00a6016404e8031013200c439f409986be000404c409d80620962046c08d00b1026e0f880d2811b00c40894059809203ac02c4053811a014c015408d80a601240fb405380a601244a9803101d9014e0248a1705fe0f6c10c802100a501de24c841b024a06942014051881e01dc15a8ac50136030c1518353069209f408282f905d60134098404f8246014200dc001024602e40dc831b062a0f0c027801a80a3023405c835701aa0f0c028801a80a7020c03383c9081e014c036803a80af0e4c1e1832300ae05da04dc3cf0115026605f824901f502461ee8173022e03a2024c00b0091023e231885c8117103c5424049800a012203ec46300e7117c03e4049809201cc009884080e7004c024807308ca07d403cc46310ad01ce0248850808710241e5849700320204115804301ce28e419e830b07720dcc0e0842d0ee9012603c804910860074039404981160074024408b80f2078a040c1dd047d01e63e0808100f201d4045407980f2022e089808988c6117c4384079849201e2040c14703e61ed4232845d0ff211940408828810f0b6c1fe408587a6033a02bc3bd00ad010e20482628007000c021401f803e010a041c06707b60bfc50b83cb025e059c098804d14d101f600e89f08087010c44480430c4501ce0f68846809311940954043892a010c0fe83a900022072022c3a910ad010e02288990092010c02287cd00e60d7c02d8a79112a01f428e85250aa60bba039c043008a01243e6889b010629e444a80730671020e022889b00920ce42238283103101ee205808e80e710f4223829b04ea13a202ac187041d01160228049008601543e7807b114a01cc128407b85fe2a2412840558752016c1af82ed05de0bc4186819908c6079c45640458092010c022820508ca1f44453805500d216d420888c1117e049c03d4045840a012402184650fa2124402280690b6a230c460809f117d01a61ea8363087a01a40c0407d86be29c40e84049809221fa03cc32f01622ada024c043045e025c23281d711061f2c2da835d110a284c50b8873110217d428f804880df118c46540498b6a012413a82e680d30f9c20783ca8097118c4184043809601a4021803680cb118c032406988c6012c021806588be27c202ac4650921012e01480438086225c021801d040d010e266801d040a007407a84651116230c02188a70efe16d40ad88c1117e049c05387d10002207a021c41101b501061f18a5e807f0d7c05f40379366116c4d8403580022052001c0650006025c00f8065006a01e41b0820f02820f9c55d80370142067c221804a804b02e404c4003803e0094001835d0302131a001c01f007e000c39f403f803e117c3ac8003881600cc1af810714b6066c02a8003008200fc0214065806a0194034806f0432266c00f8217003a269c03ac09700e7092405b406f806a019400f845f13ee01bc22f89d7024e025c00e845f13d20c0454488e505e205c4070824901bd01be006886080d300d439b80658752007a01ac03504b2007c083875e806b00d412c405f88c627aa01ac01f0ebe0074019835f006a0bb4177813f05f2067405e832280a70f6c17f8a1714d209a43a5822d0756073419a82110902228201dc26902ee01d200fc03b003e051c1f487a50ec900ee232801f028e0fa43d28562803f00ec00f89b50076007c39c404587ce299201dc465003e158a01bc3e7028201f200fc14700ca021400f89a9007601e44e0805f133a006401b82f108aa05bc21c808a807700944e28045007627043fb824b019501162da8146803f019439e8065003e021201bc019060a0c24029835900dd007e00f814700f2028c095401f806e000c0048069004a051c00f804507c6117c043814d13fe029c40740458006002401284110796011403989dd101a01ec4fe407380e621943e2807b83fe159a039c9df0ffe027c4ed404587d6142201bc069004a051c01b83e308be021c08788ef029a27fc0938171048e029c0ed8531145100de03481470b6a051c01b8017000201140ed4037804a051c00a803711b623ac47687d901e623a201bc411006e24fc4a284c109f607e40ed403782e20d8c21e8447006e026c04e803f035e03e407e80ff02fa05b42a24069801a04aa032c14700d2021403283e308ca10040128073010e03bc208845d11ae272c00c849708aa11f41df846d06160cfc488807b0f5623cc1044073804a021c0f6800108ba273c4e889cb01e61fe2032c08500d200940a3806508ca26bc10980730b6a26ac12680a480e72a544d64065810a01a4232814700ca2a54000802500e61f8449c892f126e092405285b5126901ce0008363087a111c039829b04ea00dc04d80b3007e03f40be82010fb614bc4834065952a020c414800308220d8c21e844701ae069c14d8275053212341db83bf0152026c51280b3007e02440cf80f901fa01940d880ff02fa05bc0498841146e2a3417282371219)) (q (ReplayFast.packedGroup 5 0x3e001802f012e003414b818b0016003c0028013022a00cc05c8227033a0d3400f87ab00fe009c1a28302803f0074042804d0fc6007c209400d801a000c005800d0006004c0108851075201e2010c00d0042000c00284630086092402583a9007e20c2025c07510c5010e3e183a90f91008600e81e30016008201ac13b027e087a010c0e30086003602f807100ce001c006807100be01f40258049012a118c010817f13c6049c06e885708be040401a404b80e2017c025802101120d7c0108463018e117c01a404b801a01c402f80210092012c00081ab08c607544a481270135003602f807100fa01dc231817f00920254006840b0042018c08080f10a0a13dc0fc800911b9018e22f806280ef118c010807b106101c602c805f80e20264038801d00be0074024896500e301c42f98049012a00c4231807708c6012404a803110c501c602485f300fa05fc0038095020203c428281f1005601c203ec73b075202b2034c5f300b30ea40c1401b8bfe25f200ac0070036013c00a4053803a012403985f3005201a40038049012e01cc2f9802900a6118c038805906020024431407192be00c44ec4059805205fc23180590062239c0b8886300e201de000880880b325b4554836100b225a2029c0730be600a4029876080e70124001406d8062001c268406b8206091c20b88df0a4615441dd84e10af501a64b2805f8062017a033c02100f9018e231803480b706240c5821e802f0f8c04683d3002e2afc3b683028077007401d401782160f8c00b40538092093a021c0d90005007e22687c700b9006600c801f075217cc008c0490021007e00f80190b66119400c801f0be6170441e401f8092018a00cc053003e0f6400c80690085015e1f1810d00ba17f41fe405580ba09841fe401980d2015c00c4053801e007e02a801e8087000c20487e300aa04b402980428033014c02a801f003208ac007808080af0154005801e80a7004c001800700a61614009800300a6001c2d940538026004200bcabf07f9001e0098003002e00a42318006802f001c2418182800f001c0098002800f001c00b85f300b624b201dc98b08be25d200bc3a905fe2a2404b40078092001c008c0310129001e00e8007136601cc003c011000e205422f87fa802300dc00682ff014214a400b801114d203140b5401185fe004400b803b05da0a2c08d8a6880770f6c12f847f028611c403b8474802f0bfc050852905da004400b82eb061a08d41228143016a0ef4008801705fe0f6c050852905da0bac1868235048a050c53680d1003a015c411401787b60bfc033808b01060f24036803b05d9004601480110e8e) (ReplayFast.packedGroup 4 0x7c1754013803a00ec014804908be004c0324001800e000400c801d0036009c4d68999135e26ac005895505e6084a013c01b00020074421401b80020074032800108be00741d489e8802700c44b34001800e000400980030016006c22d80010006002c0098854803701144284001806e006c0098019004e001c4c18985013e1fbc000883a804f004c03680288037001c1148013804e008401f801b00660ea40998013093900ce0198095007e006c0218133002622da021c031042900fe00d802912f6000c019c00b004f032400dc01b048e009c42280bf06be20a2013c01b001a022422f802f044e20ba00dc027003600841d480330052060a019c3a900660764024806b012900ce12380bf08c60d7c4a540278042006c02485f3012a01ac01480131171008600580028037006c00c82330036006400580cc8037006404a8003003600c400c8029002601ba00cc021003201240554021804200a4231802100260064443807b1179008606c80030032060a00fc3b30855006600c8060802700340248095002600cc04e401380920254018875e801f00bc22f8463001e012404a8031001a1d7c01989fa801f004c007801f049202fc0c1835d00e9007e007801f0002011a00fc00f0a95004e0078069009201b404a400f8006003c1d4800b0111))) (q (q (ReplayFast.packedGroup 3 0x1c0018005021a0f4c1f1801d002e006c010802501222a8410d80e5007a017402b801f059e09b41af8816804b0004001801902b229d200dc001002e006402080390825005e0008003021a0f4c00c800b002e29d43c980350436070c0e780250002004c00788288027006c009802780020a5c001401b800e004c00080190082000c1f1801d0036007c3b780e5060d007e086800507a60f8c02a401b803a004c00080030036024c005881a803700040098003004e068c00d801e804f04341e983e3010e0c0a00fc01d00260004001810d00320f4c074800b026a29d40f4879309760514012882a803700740ba846900b6) (ReplayFast.packedGroup 2 0x240018836801300140148031000600643dc400580e601a2001c00b000600140298000800b000c0008009002a025a001c00107520142000c00f00020364001806880030254009800f000a00041d482970be5004e009800f0305004e0138005800a003c2f9800f000a0162007c0010026003c01440058002)) (q (ReplayFast.packedGroup 1 0x14001801d0052002c018808f000e00240058127000a00c4014800d00060004015885701361f24027814a801700140148049000600b2004c0190092) (ReplayFast.packedGroup 0 0x40a3801100e615a40118001805e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14605 : (runProg 6 (evenMask 217) (s14605,get4 s14605 0) p14605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h66 h67 h85 h89 h122 h123
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s14605 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z6842,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u32 Z1639 32),(R Z7825 u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2678,Z5013⟩,⟨⟨Z567,(R (R Z7072 u7 7) u13 13),Z567,Z567⟩,Z1956,(R Z3103 u123 123),Z5204⟩,⟨⟨Z992,(R Z7324 u37 37),Z992,Z992⟩,(R u122 Z2172 122),Z3500,Z5689⟩,⟨⟨Z1375,(R Z7587 u89 89),Z1375,Z1375⟩,(R u112 Z2389 112),Z3884,(R Z6202 u37 37)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z6899 u6 6) u7 7) u123 123),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1712,Z2785,Z5061⟩,⟨⟨(R (R Z692 u6 6) u13 13),(R (R Z7127 u7 7) u89 89),(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,Z2004,Z3235,Z5313⟩,⟨⟨Z1041,(R Z7381 u123 123),Z1041,Z1041⟩,Z2237,Z3641,Z5826⟩,⟨⟨(R u96 Z1445 96),(R Z7693 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2437 112),Z4774,(R Z6370 u37 37)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6982 u6 6) u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1815 u67 67) u97 97),Z2864,Z5113⟩,⟨⟨Z770,(R Z7153 u7 7),Z770,Z770⟩,(R u48 Z2038 48),Z3333,Z5380⟩,⟨⟨Z1193,(R Z7455 u13 13),Z1193,Z1193⟩,(R u112 Z2285 112),Z3759,Z5974⟩,⟨⟨(R u96 Z1546 96),(R Z7712 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2485 112),Z4865,(R (R Z6720 u6 6) u89 89)⟩⟩,⟨⟨⟨(R u66 Z502 66),(R (R (R Z7014 u6 6) u37 37) u123 123),(R u66 Z502 66),(R u66 Z502 66)⟩,Z1866,(R u57 (R u49 Z2910 49) 57),Z5168⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7263 u123 123),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2079,Z3439,Z5488⟩,⟨⟨(R u96 Z1241 96),Z7525,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2340,Z3832,(R (R Z6094 u6 6) u123 123)⟩,⟨⟨(R u96 Z1599 96),(R Z7752 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2604 113),Z4929,(R (R Z6782 u13 13) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z6862 u37 37),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u96 Z1644 96),(R u113 Z2712 113),Z5019⟩,⟨⟨Z599,(R (R Z7084 u7 7) u89 89),Z599,Z599⟩,Z1960,(R Z3152 u121 121),Z5251⟩,⟨⟨Z1014,(R (R Z7345 u37 37) u89 89),Z1014,Z1014⟩,(R u122 Z2181 122),Z3515,Z5704⟩,⟨⟨Z1394,Z7601,Z1394,Z1394⟩,(R u48 Z2407 48),Z4741,Z6238⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R Z6935 u6 6) u13 13) u89 89),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1749,Z2807,Z5069⟩,⟨⟨Z704,(R Z7132 u7 7),Z704,Z704⟩,Z2010,Z3253,Z5338⟩,⟨⟨Z1134,(R (R Z7409 u13 13) u123 123),Z1134,Z1134⟩,(R u48 Z2247 48),Z3651,Z5842⟩,⟨⟨(R u96 Z1456 96),(R Z7698 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2462 48),Z4793,(R (R Z6526 u89 89) u123 123)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6986 u6 6) u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1822,Z2869,Z5132⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7162 u7 7),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2048 48),Z3351,Z5395⟩,⟨⟨Z1201,(R Z7482 u13 13),Z1201,Z1201⟩,Z2326,Z3763,(R (R Z6030 u6 6) u7 7)⟩,⟨⟨(R u96 Z1556 96),(R Z7717 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2511 113),Z4885,(R Z6730 u6 6)⟩⟩,⟨⟨⟨Z518,(R (R Z7020 u6 6) u123 123),Z518,Z518⟩,Z1905,(R u122 Z2988 122),Z5179⟩,⟨⟨(R Z931 u81 81),Z7272,(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R Z2130 u97 97) u121 121),Z3455,Z5547⟩,⟨⟨(R u96 Z1247 96),(R Z7540 u37 37),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2345,Z3868,(R Z6114 u7 7)⟩,⟨⟨(R u96 Z1603 96),(R (R Z7774 u37 37) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2617 113),Z4940,(R Z6792 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z6872 u123 123),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u96 Z1648 96),(R u113 Z2724 113),Z5032⟩,⟨⟨Z616,(R Z7097 u7 7),Z616,Z616⟩,Z1972,(R Z3181 u58 58),Z5291⟩,⟨⟨Z1022,(R (R Z7351 u89 89) u123 123),Z1022,Z1022⟩,Z2209,Z3614,Z5768⟩,⟨⟨(R (R Z1410 u89 89) u123 123),(R Z7621 u123 123),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,(R u48 Z2411 48),Z4749,Z6270⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R Z6945 u6 6) u13 13),(R u66 Z284 66),(R u66 Z284 66)⟩,Z1770,Z2820,Z5080⟩,⟨⟨Z723,(R Z7140 u7 7),Z723,Z723⟩,Z2016,(R u48 (R u32 Z3280 32) 48),Z5356⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7436 u13 13) u37 37) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2261 48),Z3680,Z5858⟩,⟨⟨Z1502,(R (R Z7703 u89 89) u123 123),Z1502,Z1502⟩,(R u112 Z2473 112),Z4824,(R Z6538 u37 37)⟩⟩,⟨⟨⟨Z386,(R (R Z6993 u6 6) u37 37),Z386,Z386⟩,Z1845,Z2887,Z5149⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7175,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2064 112),Z3395,Z5401⟩,⟨⟨(R u32 Z1215 32),Z7491,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2331,Z3799,(R Z6046 u6 6)⟩,⟨⟨(R u96 Z1561 96),(R (R Z7728 u89 89) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2551 113),Z4904,(R Z6741 u7 7)⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7036 u6 6) u123 123),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R Z1922 u69 69) u97 97),(R u122 (R Z2993 u121 121) 122),Z5189⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7282,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2136,Z3463,Z5570⟩,⟨⟨Z1315,Z7556,Z1315,Z1315⟩,(R u48 Z2364 48),Z3876,(R Z6142 u7 7)⟩,⟨⟨(R u96 Z1607 96),(R Z7796 u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2652 u50 50) u51 51),Z4950,(R Z6816 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z6890 u6 6) u7 7) u89 89),Z158,Z158⟩,(R u96 Z1652 96),Z2764,Z5043⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z7120 u7 7) u37 37) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1976,(R u122 Z3202 122),Z5301⟩,⟨⟨Z1036,(R Z7360 u123 123),Z1036,Z1036⟩,Z2226,Z3620,Z5777⟩,⟨⟨(R u32 Z1430 32),(R Z7688 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2431 112),Z4762,(R Z6310 u13 13)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z6957 u6 6) u123 123),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1799,Z2837,Z5087⟩,⟨⟨Z761,(R (R Z7148 u7 7) u37 37),Z761,Z761⟩,Z2022,(R u112 (R u96 Z3306 96) 112),Z5362⟩,⟨⟨(R u21 Z1161 21),(R (R Z7440 u13 13) u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2275 112),Z3713,(R Z5958 u7 7)⟩,⟨⟨(R u32 Z1531 32),(R (R Z7707 u37 37) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2478 112),Z4860,(R Z6602 u37 37)⟩⟩,⟨⟨⟨Z471,(R Z7002 u6 6),Z471,Z471⟩,Z1852,Z2892,Z5155⟩,⟨⟨Z883,(R Z7249 u37 37),Z883,Z883⟩,(R u112 Z2071 112),Z3427,Z5407⟩,⟨⟨(R u96 Z1229 96),(R Z7515 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2335,Z3827,(R Z6074 u6 6)⟩,⟨⟨(R u32 Z1579 32),(R Z7747 u37 37),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2555 113),Z4915,Z6757⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7053 u7 7) u13 13),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1951,Z3018,Z5198⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z7310,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u122 Z2165 122),Z3489,Z5680⟩,⟨⟨(R u122 Z1353 122),(R Z7581 u89 89),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u112 Z2378 112),Z3880,Z6180⟩,⟨⟨(R u32 Z1630 32),(R (R Z7813 u37 37) u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2673,Z4994,(R (R Z6837 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z6848 u37 37),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u32 Z1640 32),(R Z7828 u123 123),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2679,Z5014⟩,⟨⟨Z588,(R (R Z7075 u7 7) u13 13),Z588,Z588⟩,Z1957,Z3105,Z5206⟩,⟨⟨Z993,Z7325,Z993,Z993⟩,(R u122 Z2176 122),Z3503,Z5691⟩,⟨⟨Z1376,Z7591,Z1376,Z1376⟩,(R u112 Z2390 112),Z3885,Z6206⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R Z6900 u6 6) u7 7),(R u66 Z178 66),(R u66 Z178 66)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2787,Z5063⟩,⟨⟨(R (R Z693 u6 6) u13 13),(R Z7128 u7 7),(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,Z2006,Z3236,Z5328⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),(R Z7386 u123 123),(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,(R Z2240 u123 123),Z3642,Z5833⟩,⟨⟨(R u96 Z1446 96),(R (R Z7695 u89 89) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2456 48),Z4777,(R Z6494 u89 89)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6983 u6 6) u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1817 u67 67) u97 97),Z2865,Z5117⟩,⟨⟨Z773,(R Z7154 u7 7),Z773,Z773⟩,(R u48 Z2039 48),Z3335,Z5390⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7466 u13 13) u37 37) u123 123),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u112 Z2286 112),Z3760,(R Z5986 u89 89)⟩,⟨⟨(R u96 Z1547 96),(R Z7713 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2487 112),Z4866,(R (R Z6723 u6 6) u37 37)⟩⟩,⟨⟨⟨(R u66 Z503 66),(R (R Z7015 u6 6) u37 37),(R u66 Z503 66),(R u66 Z503 66)⟩,Z1870,(R u57 (R u49 Z2911 49) 57),Z5172⟩,⟨⟨Z920,(R Z7265 u37 37),Z920,Z920⟩,Z2083,Z3451,Z5497⟩,⟨⟨(R u96 Z1242 96),Z7527,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2341,Z3860,(R Z6098 u6 6)⟩,⟨⟨(R u96 Z1600 96),Z7762,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2605 113),Z4930,(R Z6784 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z6863,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u96 Z1645 96),(R u113 Z2713 113),Z5020⟩,⟨⟨Z601,(R Z7088 u7 7),Z601,Z601⟩,Z1962,(R Z3153 u121 121),Z5256⟩,⟨⟨Z1017,(R Z7346 u89 89),Z1017,Z1017⟩,Z2184,Z3553,Z5761⟩,⟨⟨Z1403,(R Z7603 u123 123),Z1403,Z1403⟩,(R u48 Z2408 48),Z4743,Z6242⟩⟩,⟨⟨⟨Z185,(R (R Z6937 u6 6) u13 13),Z185,Z185⟩,(R u66 Z1756 66),Z2817,Z5072⟩,⟨⟨Z706,(R Z7133 u7 7),Z706,Z706⟩,Z2013,(R Z3260 u123 123),Z5339⟩,⟨⟨Z1137,(R Z7410 u13 13),Z1137,Z1137⟩,(R u48 Z2253 48),Z3658,Z5848⟩,⟨⟨(R u96 Z1458 96),(R Z7699 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2469 48),Z4795,(R (R Z6528 u89 89) u123 123)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),(R (R Z6987 u6 6) u89 89),(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,Z1828,Z2870,Z5134⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7166 u7 7),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),Z3352,Z5396⟩,⟨⟨(R u32 Z1203 32),(R Z7485 u13 13),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2327,Z3764,(R Z6034 u6 6)⟩,⟨⟨(R u96 Z1557 96),(R (R Z7721 u89 89) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z4887,(R (R Z6733 u7 7) u13 13)⟩⟩,⟨⟨⟨Z519,(R (R Z7025 u6 6) u123 123),Z519,Z519⟩,(R Z1918 u97 97),(R u122 Z2989 122),Z5181⟩,⟨⟨Z936,Z7273,Z936,Z936⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3456,Z5549⟩,⟨⟨Z1250,(R (R Z7544 u37 37) u123 123),Z1250,Z1250⟩,(R u48 Z2360 48),Z3873,(R (R Z6126 u7 7) u89 89)⟩,⟨⟨(R u96 Z1604 96),(R Z7775 u37 37),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2628,Z4942,(R Z6795 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z6873,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u96 Z1649 96),(R Z2731 u85 85),Z5036⟩,⟨⟨Z617,(R Z7103 u7 7),Z617,Z617⟩,Z1973,Z3182,Z5292⟩,⟨⟨Z1023,(R Z7352 u89 89),Z1023,Z1023⟩,Z2217,Z3615,Z5770⟩,⟨⟨(R (R Z1412 u89 89) u123 123),Z7622,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,(R u112 Z2428 112),Z4752,Z6272⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z6948 u6 6) u89 89),(R u66 Z286 66),(R u66 Z286 66)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2830,Z5081⟩,⟨⟨Z724,(R (R Z7143 u7 7) u123 123),Z724,Z724⟩,Z2018,(R u48 (R u32 Z3283 32) 48),Z5357⟩,⟨⟨(R Z1143 u85 85),(R (R Z7437 u13 13) u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u112 Z2269 112),Z3707,Z5862⟩,⟨⟨Z1508,(R Z7704 u89 89),Z1508,Z1508⟩,(R u112 Z2474 112),Z4828,Z6542⟩⟩,⟨⟨⟨Z403,(R Z6994 u6 6),Z403,Z403⟩,Z1847,Z2888,Z5150⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7180 u37 37),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2065 112),Z3397,Z5402⟩,⟨⟨(R u32 Z1218 32),(R Z7512 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2332,Z3800,(R Z6048 u6 6)⟩,⟨⟨Z1572,(R (R Z7732 u89 89) u123 123),Z1572,Z1572⟩,(R u113 Z2552 113),Z4909,(R Z6747 u7 7)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7038 u7 7) u13 13),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1923 u69 69) u97 97),(R u122 (R Z2994 u121 121) 122),Z5192⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7292 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2145,Z3465,Z5571⟩,⟨⟨(R u122 Z1348 122),(R Z7566 u123 123),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u112 Z2375 112),Z3877,Z6170⟩,⟨⟨(R u96 Z1608 96),(R (R Z7801 u37 37) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2659,Z4956,(R Z6830 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6892 u6 6) u7 7),Z159,Z159⟩,(R u96 Z1653 96),Z2774,Z5045⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7121 u7 7) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1977,Z3208,Z5302⟩,⟨⟨Z1037,(R (R Z7375 u37 37) u123 123),Z1037,Z1037⟩,Z2228,Z3632,Z5784⟩,⟨⟨(R u32 Z1432 32),(R (R Z7689 u37 37) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2432 112),Z4764,(R Z6314 u13 13)⟩⟩,⟨⟨⟨Z293,(R Z6961 u6 6),Z293,Z293⟩,Z1808,Z2838,Z5096⟩,⟨⟨Z764,(R (R (R Z7150 u7 7) u37 37) u123 123),Z764,Z764⟩,Z2023,(R u112 (R u96 Z3309 96) 112),Z5374⟩,⟨⟨Z1180,(R (R (R Z7442 u13 13) u89 89) u123 123),Z1180,Z1180⟩,(R u112 Z2279 112),Z3715,Z5962⟩,⟨⟨(R u32 Z1533 32),(R (R Z7708 u37 37) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2480 112),Z4861,(R (R Z6624 u37 37) u123 123)⟩⟩,⟨⟨⟨Z472,(R (R Z7007 u6 6) u123 123),Z472,Z472⟩,Z1853,(R u57 (R u49 Z2904 49) 57),Z5156⟩,⟨⟨Z894,Z7250,Z894,Z894⟩,(R u112 Z2073 112),Z3430,Z5413⟩,⟨⟨(R u96 Z1235 96),(R (R Z7520 u89 89) u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2337,Z3829,(R Z6076 u6 6)⟩,⟨⟨(R u32 Z1580 32),Z7748,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u122 (R u113 Z2556 113) 122),Z4917,(R Z6768 u89 89)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7057 u7 7) u89 89),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1953,Z3052,Z5200⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7312 u37 37),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z2167,Z3495,Z5685⟩,⟨⟨(R Z1354 u89 89),(R Z7582 u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u112 Z2385 112),Z3881,Z6182⟩,⟨⟨(R u32 Z1632 32),(R (R Z7817 u37 37) u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2675,Z5000,(R Z6838 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z6849,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u32 Z1642 32),(R Z7832 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2680,Z5015⟩,⟨⟨Z590,(R (R Z7076 u7 7) u13 13),Z590,Z590⟩,Z1958,Z3141,Z5248⟩,⟨⟨Z999,(R Z7330 u123 123),Z999,Z999⟩,(R u122 Z2178 122),Z3505,Z5692⟩,⟨⟨Z1380,Z7592,Z1380,Z1380⟩,Z2401,Z3886,Z6210⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R Z6909 u6 6) u37 37),(R u66 Z179 66),(R u66 Z179 66)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2795,Z5066⟩,⟨⟨(R (R Z695 u6 6) u13 13),(R (R Z7129 u7 7) u37 37),(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,Z2007,Z3251,Z5330⟩,⟨⟨Z1095,(R Z7393 u123 123),Z1095,Z1095⟩,Z2242,Z3644,Z5839⟩,⟨⟨(R u96 Z1450 96),(R Z7696 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2457 48),Z4789,(R (R Z6502 u37 37) u89 89)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6984 u6 6) u37 37) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1818,Z2866,Z5128⟩,⟨⟨Z774,(R (R Z7156 u7 7) u123 123),Z774,Z774⟩,(R u48 Z2045 48),Z3337,Z5391⟩,⟨⟨(R Z1198 u85 85),(R Z7469 u13 13),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2287 112),Z3761,(R Z5998 u37 37)⟩,⟨⟨(R u96 Z1548 96),(R Z7714 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2506 113),Z4867,(R Z6724 u6 6)⟩⟩,⟨⟨⟨(R Z508 u73 73),(R Z7016 u6 6),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1899,(R u57 (R u49 Z2913 49) 57),Z5174⟩,⟨⟨(R u66 Z923 66),(R (R Z7270 u37 37) u123 123),(R u66 Z923 66),(R u66 Z923 66)⟩,(R u57 Z2086 57),Z3452,Z5525⟩,⟨⟨(R u96 Z1244 96),(R Z7531 u37 37),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2342,Z3861,(R Z6102 u7 7)⟩,⟨⟨(R u96 Z1601 96),(R Z7764 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2613 113),Z4935,(R Z6786 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6864,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u96 Z1646 96),(R u113 Z2718 113),Z5029⟩,⟨⟨Z613,(R Z7091 u7 7),Z613,Z613⟩,Z1966,(R Z3156 u121 121),Z5270⟩,⟨⟨Z1019,(R Z7347 u89 89),Z1019,Z1019⟩,Z2189,Z3575,Z5764⟩,⟨⟨(R (R Z1408 u89 89) u123 123),(R (R Z7610 u37 37) u123 123),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u48 Z2409 48),Z4744,(R Z6250 u89 89)⟩⟩,⟨⟨⟨Z186,(R (R Z6939 u6 6) u13 13),Z186,Z186⟩,(R Z1759 u97 97),Z2818,Z5076⟩,⟨⟨Z720,(R Z7136 u7 7),Z720,Z720⟩,Z2014,(R Z3262 u123 123),Z5342⟩,⟨⟨Z1140,(R Z7422 u13 13),Z1140,Z1140⟩,(R u48 Z2255 48),Z3660,Z5849⟩,⟨⟨Z1463,(R Z7700 u89 89),Z1463,Z1463⟩,(R u48 Z2471 48),Z4797,(R Z6532 u89 89)⟩⟩,⟨⟨⟨(R Z378 u7 7),(R (R (R Z6990 u6 6) u89 89) u123 123),(R Z378 u7 7),(R Z378 u7 7)⟩,Z1834,Z2878,Z5136⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7172 u7 7) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2058 112),Z3359,Z5397⟩,⟨⟨(R u32 Z1206 32),(R (R Z7488 u13 13) u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2328,Z3793,(R Z6038 u6 6)⟩,⟨⟨(R u96 Z1558 96),(R Z7722 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2549 113),Z4892,(R (R Z6737 u7 7) u89 89)⟩⟩,⟨⟨⟨Z522,(R (R Z7029 u6 6) u123 123),Z522,Z522⟩,(R (R Z1919 u69 69) u97 97),(R u122 Z2991 122),Z5182⟩,⟨⟨Z941,Z7274,Z941,Z941⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3460,Z5564⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7545 u37 37),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2361 48),Z3874,(R Z6130 u7 7)⟩,⟨⟨(R u96 Z1605 96),Z7776,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2647,Z4946,Z6796⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z6883 u123 123),(R u66 Z87 66),(R u66 Z87 66)⟩,(R u96 Z1650 96),Z2734,Z5038⟩,⟨⟨Z654,(R (R Z7118 u7 7) u89 89),Z654,Z654⟩,Z1974,(R Z3184 u58 58),Z5294⟩,⟨⟨Z1024,(R Z7354 u37 37),Z1024,Z1024⟩,Z2219,Z3616,Z5772⟩,⟨⟨(R u32 Z1418 32),(R Z7625 u123 123),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2429 112),Z4758,(R Z6294 u13 13)⟩⟩,⟨⟨⟨Z289,(R Z6952 u6 6),Z289,Z289⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2834,Z5082⟩,⟨⟨(R (R Z748 u7 7) u13 13),(R (R Z7145 u7 7) u37 37),(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,Z2019,(R u48 (R u32 Z3284 32) 48),Z5359⟩,⟨⟨(R Z1145 u85 85),(R (R Z7438 u13 13) u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u112 Z2273 112),Z3710,Z5871⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7705 u37 37) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2476 112),Z4839,(R Z6562 u123 123)⟩⟩,⟨⟨⟨Z405,(R (R Z6999 u6 6) u123 123),Z405,Z405⟩,Z1850,Z2890,Z5151⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7240 u37 37) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2067 112),Z3399,Z5404⟩,⟨⟨(R u32 Z1219 32),(R Z7513 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2333,Z3823,(R Z6050 u6 6)⟩,⟨⟨(R u32 Z1577 32),Z7734,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u122 (R u113 Z2553 113) 122),Z4911,Z6748⟩⟩,⟨⟨⟨Z545,(R (R Z7042 u7 7) u89 89),Z545,Z545⟩,Z1924,(R u122 (R Z2996 u121 121) 122),Z5194⟩,⟨⟨Z967,(R (R Z7296 u13 13) u89 89),Z967,Z967⟩,(R Z2159 u58 58),Z3467,Z5575⟩,⟨⟨(R u122 Z1351 122),(R Z7579 u89 89),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u112 Z2376 112),Z3878,(R Z6174 u13 13)⟩,⟨⟨(R u32 Z1627 32),(R (R Z7806 u37 37) u123 123),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2662,Z4981,(R (R Z6831 u37 37) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z6893 u6 6) u7 7) u37 37),Z160,Z160⟩,(R u96 Z1655 96),Z2781,Z5046⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7122 u7 7) u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z2001 u7 7) u37 37),Z3222,Z5308⟩,⟨⟨Z1038,(R Z7376 u37 37),Z1038,Z1038⟩,Z2230,Z3633,Z5817⟩,⟨⟨(R u96 Z1440 96),(R Z7690 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2433 112),Z4766,(R (R Z6318 u13 13) u37 37)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6964 u6 6),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1813 u67 67) u97 97),Z2839,Z5108⟩,⟨⟨Z765,(R (R Z7151 u7 7) u37 37),Z765,Z765⟩,Z2030,(R u112 (R u96 Z3310 96) 112),Z5376⟩,⟨⟨Z1184,(R (R Z7443 u13 13) u89 89),Z1184,Z1184⟩,(R u112 Z2280 112),Z3756,Z5966⟩,⟨⟨(R u32 Z1534 32),(R (R (R Z7710 u37 37) u89 89) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2481 112),Z4862,(R Z6626 u37 37)⟩⟩,⟨⟨⟨Z478,(R Z7008 u6 6),Z478,Z478⟩,Z1856,(R u57 (R u49 Z2907 49) 57),Z5165⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7256,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2074 112),Z3433,Z5414⟩,⟨⟨(R u96 Z1236 96),(R Z7521 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2338,Z3830,(R Z6078 u6 6)⟩,⟨⟨(R u32 Z1581 32),Z7749,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u122 (R u113 Z2557 113) 122),Z4921,(R Z6771 u37 37)⟩⟩,⟨⟨⟨(R Z563 u67 67),(R (R Z7060 u7 7) u37 37),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1954,(R Z3078 u58 58),Z5201⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z7313,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u122 Z2168 122),Z3496,Z5686⟩,⟨⟨Z1360,(R Z7583 u89 89),Z1360,Z1360⟩,(R u112 Z2387 112),Z3882,Z6184⟩,⟨⟨(R u32 Z1636 32),Z7818,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2676,Z5001,(R Z6840 u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z6861 u37 37) u123 123),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1643 96),(R Z7842 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2708 113),Z5017⟩,⟨⟨Z591,(R (R Z7081 u7 7) u13 13),Z591,Z591⟩,Z1959,Z3147,Z5250⟩,⟨⟨Z1005,(R Z7343 u89 89),Z1005,Z1005⟩,(R u122 Z2179 122),Z3506,Z5703⟩,⟨⟨Z1385,Z7598,Z1385,Z1385⟩,(R u48 Z2406 48),Z4733,Z6230⟩⟩,⟨⟨⟨(R u66 Z182 66),(R Z6925 u6 6),(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2797,Z5067⟩,⟨⟨(R Z697 u6 6),(R Z7130 u7 7),(R Z697 u6 6),(R Z697 u6 6)⟩,Z2009,Z3252,Z5333⟩,⟨⟨(R u21 Z1102 21),(R Z7397 u123 123),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2243 48),Z3649,Z5841⟩,⟨⟨(R u96 Z1452 96),(R (R Z7697 u37 37) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2460 48),Z4791,(R (R Z6504 u37 37) u89 89)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6985 u6 6) u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1821,Z2867,Z5131⟩,⟨⟨Z775,(R Z7157 u7 7),Z775,Z775⟩,(R u48 Z2047 48),Z3339,Z5393⟩,⟨⟨(R Z1200 u85 85),(R (R Z7472 u13 13) u123 123),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2292,Z3762,Z6002⟩,⟨⟨(R u96 Z1549 96),(R (R Z7716 u89 89) u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2507 113),Z4881,(R (R Z6729 u6 6) u123 123)⟩⟩,⟨⟨⟨Z512,(R Z7017 u6 6),Z512,Z512⟩,Z1900,(R u122 Z2986 122),Z5177⟩,⟨⟨(R u66 Z926 66),(R Z7271 u37 37),(R u66 Z926 66),(R u66 Z926 66)⟩,Z2110,Z3454,Z5544⟩,⟨⟨(R u96 Z1245 96),(R Z7537 u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2343,Z3866,(R (R Z6110 u7 7) u13 13)⟩,⟨⟨(R u96 Z1602 96),(R Z7768 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2614 113),Z4936,(R Z6787 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z6867 u123 123),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u96 Z1647 96),(R u113 Z2719 113),Z5030⟩,⟨⟨Z614,(R (R Z7093 u7 7) u123 123),Z614,Z614⟩,Z1970,(R Z3179 u58 58),Z5273⟩,⟨⟨Z1021,(R Z7349 u89 89),Z1021,Z1021⟩,Z2204,Z3613,Z5766⟩,⟨⟨(R (R Z1409 u89 89) u123 123),(R Z7616 u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u48 Z2410 48),Z4745,Z6254⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6944 u6 6) u13 13) u123 123),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1765,Z2819,Z5078⟩,⟨⟨Z721,(R Z7139 u7 7),Z721,Z721⟩,Z2015,(R u48 (R u32 Z3274 32) 48),Z5353⟩,⟨⟨Z1141,(R (R Z7434 u13 13) u89 89),Z1141,Z1141⟩,(R u48 Z2260 48),Z3675,Z5852⟩,⟨⟨Z1466,(R Z7701 u89 89),Z1466,Z1466⟩,(R u112 Z2472 112),Z4816,Z6534⟩⟩,⟨⟨⟨Z383,(R (R Z6991 u6 6) u89 89),Z383,Z383⟩,Z1843,Z2879,Z5137⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7174,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2061 112),Z3394,Z5399⟩,⟨⟨(R u32 Z1210 32),(R Z7490 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2329,Z3794,(R (R Z6042 u6 6) u13 13)⟩,⟨⟨(R u96 Z1559 96),(R (R Z7725 u89 89) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u122 (R u113 Z2550 113) 122),Z4899,(R (R Z6740 u7 7) u37 37)⟩⟩,⟨⟨⟨Z531,(R Z7030 u6 6),Z531,Z531⟩,(R (R Z1920 u69 69) u97 97),(R u122 Z2992 122),Z5188⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7276 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3462,Z5566⟩,⟨⟨Z1307,(R Z7550 u123 123),Z1307,Z1307⟩,(R u48 Z2363 48),Z3875,(R Z6132 u7 7)⟩,⟨⟨(R u96 Z1606 96),(R Z7780 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2651 u50 50) u51 51),Z4948,Z6808⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6886 u6 6) u7 7) u13 13),Z141,Z141⟩,(R u96 Z1651 96),Z2750,Z5040⟩,⟨⟨Z660,(R (R Z7119 u7 7) u89 89),Z660,Z660⟩,Z1975,(R u122 Z3189 122),Z5296⟩,⟨⟨Z1030,Z7355,Z1030,Z1030⟩,Z2224,Z3619,Z5775⟩,⟨⟨(R u32 Z1419 32),(R Z7632 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2430 112),Z4761,(R (R Z6306 u13 13) u89 89)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z6954 u6 6),(R u66 Z291 66),(R u66 Z291 66)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2836,Z5086⟩,⟨⟨(R Z749 u7 7),(R (R Z7146 u7 7) u37 37),(R Z749 u7 7),(R Z749 u7 7)⟩,Z2021,(R u112 (R u96 Z3300 96) 112),Z5361⟩,⟨⟨Z1148,(R (R Z7439 u13 13) u89 89),Z1148,Z1148⟩,(R u112 Z2274 112),Z3712,(R Z5954 u6 6)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7706 u37 37) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2477 112),Z4847,Z6574⟩⟩,⟨⟨⟨Z459,(R Z7000 u6 6),Z459,Z459⟩,Z1851,Z2891,Z5153⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7246 u89 89) u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2070 112),Z3420,Z5406⟩,⟨⟨(R u32 Z1221 32),(R (R Z7514 u37 37) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2334,Z3826,(R (R Z6058 u6 6) u89 89)⟩,⟨⟨(R u32 Z1578 32),(R (R Z7746 u37 37) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2554 113),Z4914,(R Z6756 u37 37)⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R Z7049 u7 7),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1948 u6 6) u37 37),(R u122 (R Z2997 u121 121) 122),Z5196⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7305 u13 13) u123 123),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z2164,Z3488,Z5582⟩,⟨⟨(R u122 Z1352 122),(R (R Z7580 u37 37) u89 89),(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u112 Z2377 112),Z3879,Z6178⟩,⟨⟨(R u32 Z1628 32),(R (R Z7810 u37 37) u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2663,Z4992,(R Z6832 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6894 u6 6) u7 7),Z161,Z161⟩,(R u96 Z1658 96),Z2782,Z5052⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z7126 u7 7) u89 89) u123 123),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R Z2002 u7 7),Z3234,Z5309⟩,⟨⟨Z1039,Z7377,Z1039,Z1039⟩,(R Z2236 u123 123),Z3639,Z5819⟩,⟨⟨(R u96 Z1444 96),(R Z7691 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2435 112),Z4768,(R (R Z6342 u13 13) u123 123)⟩⟩,⟨⟨⟨Z346,(R (R Z6969 u6 6) u123 123),Z346,Z346⟩,(R (R Z1814 u67 67) u97 97),Z2841,Z5109⟩,⟨⟨Z768,(R Z7152 u7 7),Z768,Z768⟩,(R u48 Z2035 48),Z3328,Z5378⟩,⟨⟨Z1191,(R Z7446 u13 13),Z1191,Z1191⟩,(R u112 Z2281 112),Z3758,(R Z5970 u13 13)⟩,⟨⟨(R u32 Z1535 32),(R (R Z7711 u37 37) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2483 112),Z4864,(R Z6712 u123 123)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7009 u6 6) u37 37),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1858,(R u57 (R u49 Z2908 49) 57),Z5166⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7258,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2076 112),Z3434,Z5417⟩,⟨⟨(R u96 Z1238 96),(R Z7523 u37 37),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2339,Z3831,(R Z6086 u6 6)⟩,⟨⟨(R u32 Z1582 32),Z7750,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2602 113),Z4927,(R Z6777 u123 123)⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z7071 u7 7) u13 13) u89 89),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1955,(R u122 Z3092 122),Z5202⟩,⟨⟨Z989,(R Z7321 u89 89),Z989,Z989⟩,(R u122 Z2170 122),Z3498,Z5687⟩,⟨⟨Z1374,(R (R Z7586 u89 89) u123 123),Z1374,Z1374⟩,(R u112 Z2388 112),Z3883,Z6194⟩,⟨⟨(R u32 Z1638 32),(R Z7821 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2677,Z5012,Z6841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14605 ok14605)
