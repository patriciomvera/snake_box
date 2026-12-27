import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s38700 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3522863) (lf 9002758790178584969242) (lf 2113540)) (node (lf 98967590600869) (lf 9150296715071022415900) (lf 98967590600869) (lf 98967590600869)) (node (lf 1450145) (lf 9372081032898448162936) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7305604282303086018568) (lf 14967070927) (lf 14967070927))) (node (node (lf 11476787339) (lf 3457393) (lf 9224471005331995918372) (lf 11476787339)) (node (lf 11068316686594672508940) (lf 6862963501421172195358) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132458688525) (lf 765700456868823054) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980467917) (lf 747674506507747340) (lf 16980467917) (lf 16980467917))) (node (node (lf 7600842263877932630150) (lf 6715326490739862650896) (lf 9002956974950468698186) (lf 7600842263877932630150)) (node (lf 12483739828) (lf 7600842279266732589100) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 765702107411333156) (lf 16174948553) (lf 16174948553)) (node (lf 16712114361) (lf 765690004797292558) (lf 16712114361) (lf 16712114361))) (node (node (lf 120407060603019) (lf 9298113855443775946768) (lf 120407060603019) (lf 120407060603019)) (node (lf 16845856939) (lf 9371873831031705026614) (lf 16845856939) (lf 16845856939)) (node (lf 51133398278219) (lf 108862456578118) (lf 51133398278219) (lf 51133398278219)) (node (lf 3482023) (lf 909811792090447892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3293511) (lf 7748542322750639390746) (lf 1155205)) (node (lf 1035923583082487942) (lf 7600842270470639566876) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 1157516372826439688) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 7305658325498614562824) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9887797121271134789636) (lf 3195259) (lf 9002920926362240368678) (lf 9887797121271134789636)) (node (lf 26941189349415) (lf 7822257243650597011486) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810637) (lf 88520216461326) (lf 1810637) (lf 1810637)) (node (lf 1648386740367253550) (lf 9002704739286475030540) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 97316510998665) (lf 7379454313390888255504) (lf 1126034055449444462) (lf 97316510998665)) (node (lf 65424767508519) (lf 9150404811357684154414) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995624981) (lf 1125990075454144548) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372081034554964132026) (lf 6125057700878335901710) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51129237069837) (lf 7600761203478323494936) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 8043744288718243676218) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 1126010968322555978) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326223) (lf 909818389160312852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 11879653543) (lf 9150422815860589019164) (lf 11879653543) (lf 11879653543)) (node (lf 48933166964745) (lf 88520081440780) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 891787500392595464) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3539327) (lf 9002902914162754109482) (lf 112711552966797)) (node (lf 105015105872015) (lf 8855392005370522796062) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 10805428244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 9002758782482003574796) (lf 2007157) (lf 2007157))) (node (node (lf 12282224793) (lf 7895990169053459496976) (lf 12282224793) (lf 12282224793)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 1125991174495322145) (lf 65427317907539) (lf 65427317907539)) (node (lf 2089087) (lf 7305676343195658960910) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 9297870665461944008728) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 9371873843126332932172) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 630578715964833800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 1098987168514752532) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261111941) (lf 3408225) (lf 891802893555384356) (lf 110512261111941)) (node (lf 102816082665643) (lf 8855401011470265925660) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 1157540562351046668) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081577) (lf 9224470989938833129480) (lf 16712081577) (lf 16712081577))) (node (node (lf 87420906365067) (lf 5829873768000938803216) (lf 9224471008630530801706) (lf 87420906365067)) (node (lf 7583703081) (lf 9371765736944066543656) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 1157533966220705818) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004367540) (lf 7748542315054057996300) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573028833030774792) (lf 7527172381168909221904) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624059232283) (lf 9372080992216517935150) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 93469293789226) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 909805197973864462) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 9371927857734559154200) (lf 1319069) (lf 1319069)) (node (lf 1056825) (lf 9372026966613175435342) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 7748272096877392019464) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 1126034055449444372) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 9262121092) (lf 3359035) (lf 7453250302382673575962) (lf 9262121092)) (node (lf 1368103) (lf 7600815248872875294748) (lf 1368103) (lf 1368103)) (node (lf 14295867593) (lf 93469293944874) (lf 14295867593) (lf 14295867593)) (node (lf 17114587351) (lf 9002704737087451774984) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624500363) (lf 3211639) (lf 7748398214159633039398) (lf 13624500363)) (node (lf 103915460059301) (lf 8043564129339985739806) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495245659191222284) (lf 1157533965415399438) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16174915757) (lf 945832893064839180) (lf 16174915757) (lf 16174915757))) (node (node (lf 1187857) (lf 7600770206279531741200) (lf 111058594152522) (lf 1187857)) (node (lf 16241868982) (lf 8043618180232095678508) (lf 16241868982) (lf 16241868982)) (node (lf 50033618231379) (lf 1157533966891794468) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 78072707710990) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 9371927853336512643088) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124085) (lf 9371927874227233570870) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195859) (lf 141300532691014) (lf 67626341195859) (lf 67626341195859)) (node (lf 3178761) (lf 84670314397716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 9224281848650087874586) (lf 11208302727)) (node (lf 31338833174565) (lf 9371729701549977747484) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393167559) (lf 891801246032773128) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 9002758780282980319240) (lf 2105567) (lf 2105567))) (node (node (lf 95118293049483) (lf 3309947) (lf 9002956955159259398182) (lf 95118293049483)) (node (lf 25841409253391) (lf 9150422816960100646942) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 88521021014036) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723024) (lf 6272631652368769122316) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 7674638256168252850316) (lf 8855193839290336739344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570728486) (lf 8043618181331607306286) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564368595) (lf 1157518573862993958) (lf 14564368595) (lf 14564368595)) (node (lf 68727732084797) (lf 7748371179367729233934) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280076) (lf 9150287705672744402968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 9150566947541339553850) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1157562557281550418) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490065) (lf 91267384262676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205143287027277828) (lf 3277139) (lf 9002758795676143108132) (lf 9740205143287027277828)) (node (lf 11879653541) (lf 8855337961075482624028) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 1157515273583230988) (lf 14027399367) (lf 14027399367)) (node (lf 958501) (lf 909801898902110216) (lf 958501) (lf 958501))) (node (node (lf 7527046286980976582794) (lf 6346364587667236257808) (lf 909820590599782442) (lf 7527046286980976582794)) (node (lf 855780697969082510) (lf 9298140884738121613342) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114912858267791) (lf 137449758998548) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131061) (lf 7453250294686092181516) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282224775) (lf 9297942718657935556624) (lf 12282224775) (lf 12282224775)) (node (lf 12416639157) (lf 9371900848231422787630) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 891806189405683745) (lf 14564384979) (lf 14564384979)) (node (lf 115457138711704186097745982) (lf 9002776797980024717326) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14966579355) (lf 9297915701458217795608) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 6272523563778688778248) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 111058056986644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 7748542328248197529636) (lf 110512261243017)) (node (lf 129205167055019) (lf 9371927859933582409756) (lf 129205167055019) (lf 129205167055019)) (node (lf 181425459019851) (lf 88520082243596) (lf 181425459019851) (lf 181425459019851)) (node (lf 136355549855912) (lf 6051171644292049518604) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 113809185431687) (lf 6862891436130552741904) (lf 9002920943954426413126) (lf 113809185431687)) (node (lf 11879702673) (lf 9298059825442386935848) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1157540563290570778) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 9224281840953506480140) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 8855337954478412857360) (lf 1269787) (lf 1269787)) (node (lf 67623924883483) (lf 9371873829932193398836) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 93466407551009) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 945833994992893966) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 6198817663272125448220) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 747672307484491784) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 7305649328194964455450) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 765696606967513114) (lf 2483101701)) (node (lf 161631833538599) (lf 9371702679952213475356) (lf 161631833538599) (lf 161631833538599)) (node (lf 14228750536) (lf 725157614459142152) (lf 14228750536) (lf 14228750536)) (node (lf 17114587295) (lf 6272631650169745866760) (lf 17114587295) (lf 17114587295))) (node (node (lf 42332338626565) (lf 3342711) (lf 7453376409769309945894) (lf 42332338626565)) (node (lf 11611234445) (lf 9371729702649489375262) (lf 11611234445) (lf 11611234445)) (node (lf 14832738507) (lf 945844441963970574) (lf 14832738507) (lf 14832738507)) (node (lf 131957100478636) (lf 1125976880844013580) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 44531361882121) (lf 8855148803294062952464) (lf 1126010965705277514) (lf 44531361882121)) (node (lf 11363716799950966136852) (lf 9371873825534146887724) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823505596499) (lf 90167335747617) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104218) (lf 6051225688587089690638) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 981886983952629915) (lf 5829873772398985314328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 8043681238323460374586) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 945866983227408458) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326217) (lf 891802890870751252) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 9224317877447106904090) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 7822239228152575868956) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127008023109831) (lf 945844441561317384) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105565) (lf 7453250292487068925960) (lf 2105565) (lf 2105565))) (node (node (lf 95117487743109) (lf 3416479) (lf 91267384852518) (lf 95117487743109)) (node (lf 61026049777679) (lf 7600977379558972555294) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 93461307203604) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974481) (lf 738667312084975628) (lf 1974481) (lf 1974481))) (node (node (lf 29139004497941) (lf 6420241635954756255760) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292327) (lf 8855337970971087274030) (lf 12819292327) (lf 12819292327)) (node (lf 16443416787) (lf 1157536166049300518) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227422780) (lf 6272640660667535507470) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 846764701413228684) (lf 6420178589958019465240) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341815) (lf 9372062984415078187066) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 17247944814) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 945849385739436052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92918464454791) (lf 3424597) (lf 7453250307880231714852) (lf 92918464454791)) (node (lf 11879653513) (lf 7822347314543632957468) (lf 11879653513) (lf 11879653513)) (node (lf 14564270279) (lf 765700456734605324) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 945830695921139720) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 7526956208386795044880) (lf 945849387618811946) (lf 25840603766799)) (node (lf 3288719405) (lf 9372080983420424912926) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 747686059164614682) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641320661) (lf 765688910386118668) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117658348617862) (lf 9150404794865009737744) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416622761) (lf 9371909855430677545006) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 909820588183601185) (lf 14430134471) (lf 14430134471)) (node (lf 1153061709118423230) (lf 7748524301755060109326) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14966579343) (lf 9371765728147973521432) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 9150548944137946316878) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 630578722004631560) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 115456103563284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379454317793297612932) (lf 3244399) (lf 9224281854147646013476) (lf 7379454317793297612932)) (node (lf 1053937981860438154) (lf 6420223629252828135454) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410416439435) (lf 141296773791758) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 7453124193896525578252) (lf 2056427) (lf 2056427))) (node (node (lf 96217938911371) (lf 8043483056850111528976) (lf 9002956972751445442630) (lf 96217938911371)) (node (lf 16174686381) (lf 9371873823335123632168) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 1157559254988521498) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 9224317869750525509644) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50031738740763) (lf 7822347307946563190800) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845873339) (lf 9298059833138968330294) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 1125993376136511530) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1125977980356378638) (lf 3260675) (lf 3260675))) (node (node (lf 2751766533) (lf 6862900449926877265948) (lf 2751766533) (lf 2751766533)) (node (lf 2105535) (lf 9298239994716249522262) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 945830694041583624) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 9002749782979330211866) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9463472261) (lf 3162439) (lf 891797395997245466) (lf 9463472261)) (node (lf 100617059360903) (lf 8043555121041219354652) (lf 100617059360903) (lf 100617059360903)) (node (lf 14228750468) (lf 141296371138568) (lf 14228750468) (lf 14228750468)) (node (lf 761937) (lf 738665113061720072) (lf 761937) (lf 761937))) (node (node (lf 42334217805837) (lf 3473785) (lf 891803993603883046) (lf 42334217805837)) (node (lf 11611185293) (lf 8855256897381701435422) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 88520216395790) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849055752) (lf 6346436645261274316816) (lf 1098993765719113810) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 7600869301964008489006) (lf 16443220149) (lf 16443220149)) (node (lf 133055538430163) (lf 1157559255659610148) (lf 133055538430163) (lf 133055538430163)) (node (lf 139105067032763) (lf 7748326143371455447054) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 15944730714125) (lf 6641530511643681980440) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107757) (lf 8043708259921224646714) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 111059332350026) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 90167872618516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1098962979393536026) (lf 1122313)) (node (lf 101716168335525) (lf 7527109337371195686940) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575462789254) (lf 88519813808136) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1777825) (lf 765686711362863112) (lf 1777825) (lf 1777825))) (node (node (lf 112711552868493) (lf 3539325) (lf 1125991174495977510) (lf 112711552868493)) (node (lf 97318524477583) (lf 8043708244528061857822) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330891) (lf 108862456250388) (lf 61029271330891) (lf 61029271330891)) (node (lf 2007283) (lf 7305658327697637818380) (lf 2007283) (lf 2007283))) (node (node (lf 10182836931263069331460) (lf 7379481334988652527632) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655849) (lf 7896134300734210031662) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 141298385141798) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 747675610851360782) (lf 16980549853) (lf 16980549853))) (node (node (lf 990895282853224588) (lf 7600770210677578252312) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 9298113886230101524552) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 1126034058066739316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 1125993373518610452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454789) (lf 3359067) (lf 765702104525652004) (lf 92918464454789)) (node (lf 1342104577880981547) (lf 7896161312436369653788) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1777865) (lf 1157533965281181708) (lf 1777865) (lf 1777865)) (node (lf 16711999689) (lf 1098953083654619144) (lf 16711999689) (lf 16711999689))) (node (node (lf 1215997190170869775) (lf 8043465042451602014224) (lf 1098971775352291370) (lf 1215997190170869775)) (node (lf 3288703017) (lf 9297942731852075089960) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 1157518573057687578) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905641074869) (lf 891789699415851020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 7896044212248988041232) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9298239972726016966702) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 945849391041364010) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 9224263827654508593166) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 9298059816646293913624) (lf 270365) (lf 270365)) (node (lf 516129) (lf 9150566958536455831630) (lf 516129) (lf 516129)) (node (lf 14832853197) (lf 6124958618387998687240) (lf 14832853197) (lf 14832853197)) (node (lf 3326245) (lf 134148204118036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10403029131) (lf 3342703) (lf 1098968476817408036) (lf 10403029131)) (node (lf 26941055131685) (lf 8855193846986918133790) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173263995018) (lf 738678859104550926) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846250155) (lf 639588120819515404) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 6198817656675055681552) (lf 108859570896966) (lf 113810124955783)) (node (lf 8855234388183685070992) (lf 9298239969427482083368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 1157562553523453978) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393785) (lf 1098955282812141580) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87421711769739) (lf 9298086833846011674640) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325083) (lf 7896134305132256542774) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 1157536168196784198) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 738675003700232212) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 7822131141761518780444) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 9372063002007264231514) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1125974681820758024) (lf 8523604047) (lf 8523604047)) (node (lf 3391789) (lf 7305658335394219212826) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 747682208457998362) (lf 1106053)) (node (lf 94569275629700) (lf 9297870667660967264284) (lf 94569275629700) (lf 94569275629700)) (node (lf 2105521) (lf 88520216551438) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 7453178234893030866952) (lf 17114587355) (lf 17114587355))) (node (node (lf 13624270987) (lf 3482023) (lf 1125990074984349732) (lf 13624270987)) (node (lf 11068316686594672459788) (lf 8043555122140730982430) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1495245659191222346) (lf 1157518572252381198) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16980467885) (lf 765688905285664780) (lf 16980467885) (lf 16980467885))) (node (node (lf 7600842271574581174410) (lf 6862900443329807499280) (lf 945866980341727306) (lf 7600842271574581174410)) (node (lf 133053390700724) (lf 8855220876281263800364) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027399313) (lf 891802890870751265) (lf 14027399313) (lf 14027399313)) (node (lf 136905641107641) (lf 891790796242714638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073885339) (lf 8043744265628499492880) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845856923) (lf 8855392018564662329398) (lf 16845856923) (lf 16845856923)) (node (lf 51133398212635) (lf 141300532625478) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 945840589646282772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3342663) (lf 909811794506760218) (lf 1351813)) (node (lf 1035927981128999046) (lf 7822203199355556839452) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 765686706262515720) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827037) (lf 7453232278088559411208) (lf 1827037) (lf 1827037))) (node (node (lf 86321394720907) (lf 3219847) (lf 909818392113397798) (lf 86321394720907)) (node (lf 26941189316623) (lf 7896044219945569435678) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738445) (lf 141296774594574) (lf 14832738445) (lf 14832738445)) (node (lf 1648379043718479918) (lf 693631316348059660) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 114908697043081) (lf 7600815242275805528080) (lf 1126034055449460852) (lf 114908697043081)) (node (lf 65425170161703) (lf 9371765740242601426990) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158293) (lf 1157562554194542628) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 6272631653468280750094) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569883) (lf 7895909108658213191704) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091067) (lf 9298122885732774887482) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 1157562556744679498) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408145) (lf 945847186716147732) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 7453232293481722200100) (lf 40134926016521)) (node (lf 101716168335497) (lf 9297996768450533867548) (lf 101716168335497) (lf 101716168335497)) (node (lf 1477229061658452038) (lf 141296639574028) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1990887) (lf 9002902895471056437256) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 5756068777307456864272) (lf 891806192627138602) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 8043744273325080887326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 17247879188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 747674511876603916) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708441) (lf 8043564121643404345360) (lf 14429708441) (lf 14429708441)) (node (lf 3825541145) (lf 9371873826633658515502) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 1125991177113255974) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243729007) (lf 7453250295785603809294) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10551960982613844549658) (lf 6862945483724127797272) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 5682227753418909384712) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 108859570569236) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 9002902910864219226148) (lf 92919001391241)) (node (lf 96218878664843) (lf 8855419025868775440412) (lf 96218878664843) (lf 96218878664843)) (node (lf 1486237360290627659) (lf 88520082178060) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174882985) (lf 1125974681821560840) (lf 16174882985) (lf 16174882985))) (node (node (lf 96216999387275) (lf 6198808649475800924176) (lf 1125993373519233066) (lf 96216999387275)) (node (lf 7583703057) (lf 8043618178033072422952) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 909815645750247450) (lf 5436465225) (lf 5436465225)) (node (lf 1135041812513849524) (lf 909804097925365772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107194376) (lf 7600959357463881646096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 9371765743541136310324) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 141298653577258) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 9224281842053018107918) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 9298239960631389061144) (lf 1319065) (lf 1319065)) (node (lf 401441) (lf 9372062995410194464846) (lf 401441) (lf 401441)) (node (lf 14832803997) (lf 639585921259388936) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 137447141720084) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 7748398207562563272730) (lf 1089541)) (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963845) (lf 17247879201) (lf 13758963845) (lf 13758963845)) (node (lf 14967038111) (lf 693629117324804104) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 765703203500408870) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 8855220868584682405918) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432139) (lf 909815644944941070) (lf 14027432139) (lf 14027432139)) (node (lf 16980222125) (lf 76973196083212) (lf 16980222125) (lf 16980222125))) (node (node (lf 9346855575561) (lf 7822131135164449013776) (lf 1126010965705211978) (lf 9346855575561)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 909817295487451172) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979451) (lf 1098956382188765198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868939) (lf 9298239956233342550032) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 1126008769299300422) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 1125984577425457172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3490121) (lf 945840591525789722) (lf 13355786375)) (node (lf 22542605918217) (lf 6862999529118679597084) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 1157533965012746248) (lf 113812943986823) (lf 113812943986823)) (node (lf 1826977) (lf 747672312853348360) (lf 1826977) (lf 1826977))) (node (node (lf 112710479093899) (lf 3342715) (lf 945847189132427302) (lf 112710479093899)) (node (lf 61026049810471) (lf 9297996769550045495326) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806795) (lf 90170758299668) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323012656) (lf 7305649320498383061004) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252850312) (lf 9150341744470226436112) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639143) (lf 8855274920576303972398) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771155) (lf 891803996489564198) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025499227619420) (lf 738668411596603406) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736230924) (lf 9371648634557661675544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 9298140900131284402234) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 134151224066158) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522833) (lf 1125991174495322132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205152083120300036) (lf 3293523) (lf 747687706016137252) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 9298059818845317169180) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270279) (lf 747686058225090572) (lf 14564270279) (lf 14564270279)) (node (lf 23891705892) (lf 9002920909869565952008) (lf 23891705892) (lf 23891705892))) (node (node (lf 7527046286980775231620) (lf 6420151563962208682000) (lf 9002920928561263624234) (lf 7527046286980775231620)) (node (lf 855780697969049742) (lf 9371927861033094037534) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 738675003700289562) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 7748398199865981878284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905055) (lf 9371729694952907980816) (lf 14429905055) (lf 14429905055)) (node (lf 12416639145) (lf 8855401021365870575662) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 891806195512819754) (lf 14564384967) (lf 14564384967)) (node (lf 115457138711701987074490430) (lf 765690009897746446) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606218076303) (lf 7600842268271616311320) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 8855392031758801862734) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 7305541231908302716936) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 1098989367538040852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 6198790635083801870468) (lf 3539297) (lf 909817292064899108) (lf 6198790635083801870468)) (node (lf 129204361715851) (lf 9298239962830412316700) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410416455883) (lf 1125988426924900364) (lf 120410416455883) (lf 120410416455883)) (node (lf 131956832010408) (lf 6124958620587021942796) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 96217938927759) (lf 7379400270195359711248) (lf 909835984299442246) (lf 96217938927759)) (node (lf 16174686383) (lf 7822347321140702724136) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 88521021702170) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 945832894944395276) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 9298059812248247402512) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 9371927873127721943092) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384981) (lf 93469293854762) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 9224317870850037137422) (lf 3219847) (lf 3219847))) (node (node (lf 24741763391493) (lf 6346391615862070296604) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564857) (lf 9372081013107238862932) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 765686706262409224) (lf 6376087639) (lf 6376087639)) (node (lf 3506473) (lf 7453223280784909303834) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1409392645) (lf 3506497) (lf 9224137733462011756570) (lf 1409392645)) (node (lf 100617059377319) (lf 6420241642551826022428) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924391044) (lf 639585922534457352) (lf 116561924391044) (lf 116561924391044)) (node (lf 778333) (lf 7305649318299359805448) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3408249) (lf 7748524314949199642662) (lf 24740957921293)) (node (lf 11879686309) (lf 6862999530218191224862) (lf 11879686309) (lf 11879686309)) (node (lf 1679563) (lf 945833995731091470) (lf 1679563) (lf 1679563)) (node (lf 138554170245292) (lf 6051225687487578062860) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 82208726765350394861289480) (lf 9150296708473952649232) (lf 1098993765584846930) (lf 82208726765350394861289480)) (node (lf 12416622757) (lf 9371927868729675431980) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 90170758905892) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936701104186) (lf 6125012664882062114830) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 981886983818403978) (lf 6198808653873847435288) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074909) (lf 8043699252721969889338) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 1157540566511796298) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 909817289648668692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3260747) (lf 1098962979259269146) (lf 1368199)) (node (lf 10920724719606218145800) (lf 8855256896282189807644) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575865450695) (lf 88519813742600) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810593) (lf 7748398197666958622728) (lf 1810593) (lf 1810593))) (node (node (lf 112709673787525) (lf 3441021) (lf 1125991174495911974) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 8043699237328807100446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 93469293232148) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974449) (lf 738667312621846540) (lf 1974449) (lf 1974449))) (node (node (lf 46731190542357) (lf 7379472327789397770256) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 9298059828740921819182) (lf 1564855) (lf 1564855)) (node (lf 16443449557) (lf 945847192018108454) (lf 16443449557) (lf 16443449557)) (node (lf 14020102025498824769596) (lf 7305658328797149446158) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 990879889489084556) (lf 6641539518842936737816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 9372080998813587701818) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 141304022384750) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326229) (lf 93465870680084) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110510650499207) (lf 3473749) (lf 7748398213060121411620) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 8043708243428550230044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 1157518572118163468) (lf 13490512009) (lf 13490512009)) (node (lf 16712081639) (lf 9002956938666584981512) (lf 16712081639) (lf 16712081639))) (node (node (lf 43432789811215) (lf 7600743184681767469072) (lf 9002956957358282653738) (lf 43432789811215)) (node (lf 3288719401) (lf 7379481348182792060968) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728646) (lf 1157516374034399258) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905641320629) (lf 9224137725765430362124) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117659959279768) (lf 9297978747454954586128) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416622745) (lf 8855419035764380090414) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 909820594022334506) (lf 14967038151) (lf 14967038151)) (node (lf 140754602934462) (lf 891790798927478798) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 8191210140627843104910) (lf 8043618169236979400728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9298122896727891165262) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 630578722541502472) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 1098993765584617492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7379454317793767399558) (lf 3260783) (lf 945846089083928612) (lf 7379454317793767399558)) (node (lf 1053944578930204810) (lf 7379454321087469649950) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1053962173398221003) (lf 725164211931660302) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925323) (lf 7748272099076415275020) (lf 1925323) (lf 1925323))) (node (node (lf 113810124955787) (lf 8855139796094808195088) (lf 945864781318471750) (lf 113810124955787)) (node (lf 11879653521) (lf 8855392010868080934952) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 88521021767706) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 1098955282677874700) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270046982769180699) (lf 7896134284241535614992) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103916399583387) (lf 9371846809433940754486) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368585) (lf 1157562554597195818) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 1098956382323769358) (lf 3285391) (lf 3285391))) (node (node (lf 3020201989) (lf 7379409283991684235292) (lf 3020201989) (lf 3020201989)) (node (lf 1548473) (lf 9372026971011221946454) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 74774172827656) (lf 6376054863) (lf 6376054863)) (node (lf 3260715) (lf 738675009203240986) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 11074084997) (lf 3211591) (lf 9002902905366661087258) (lf 11074084997)) (node (lf 127005875364007) (lf 9297933718055750565916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 725164211529007112) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 738665113598590984) (lf 761889) (lf 761889))) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 9224263840848648126502) (lf 9887652997286160605188)) (node (lf 12684992653) (lf 9150404802561591132190) (lf 12684992653) (lf 12684992653)) (node (lf 13758980237) (lf 141296774529038) (lf 13758980237) (lf 13758980237)) (node (lf 62129856700463) (lf 7453178237092054122508) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 6420223621556246741008) (lf 9224471030620763357266) (lf 79724190736521)) (node (lf 16443154597) (lf 7600878309163263246382) (lf 16443154597) (lf 16443154597)) (node (lf 133055538446547) (lf 90170758971428) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204578660539) (lf 693632415322816526) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 33537051025429) (lf 6862891440528599253016) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107741) (lf 9298086856935755857978) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 141300801060938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 1125990074983677972) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133315338245) (lf 3457357) (lf 9224470999834437779482) (lf 40133315338245)) (node (lf 92919941079177) (lf 7822257242551085383708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575865442438) (lf 1125988426656464904) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105553) (lf 9224137723566407106568) (lf 2105553) (lf 2105553))) (node (node (lf 95118293049477) (lf 3359103) (lf 7453376411968333201450) (lf 95118293049477)) (node (lf 105015105904807) (lf 8855364983772758523934) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556239) (lf 141300532297748) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315731) (lf 7453232280287582666764) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046451145187332) (lf 7527055287578597376016) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 1157559255793827878) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549821) (lf 9002758783581515202574) (lf 16980549821) (lf 16980549821))) (node (node (lf 1302559) (lf 8043492068447412797464) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9298239987019668127816) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 1157562559563251828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 909835981346619412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110510650499205) (lf 3391835) (lf 9224137738959569895460) (lf 110510650499205)) (node (lf 163830319906859) (lf 8043735265026314502172) (lf 163830319906859) (lf 163830319906859)) (node (lf 14564270217) (lf 909815644810723340) (lf 14564270217) (lf 14564270217)) (node (lf 16711999657) (lf 74774710435848) (lf 16711999657) (lf 16711999657))) (node (node (lf 1216014782356914191) (lf 8855121781696298680336) (lf 93466408108074) (lf 1216014782356914191)) (node (lf 3288702993) (lf 9371729708147047514152) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378695822) (lf 891797393312587802) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664330421) (lf 9002902897670079692812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759285257) (lf 8043618164838932889616) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 945849388893880362) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 7748542316153569624078) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 9371864807339775852568) (lf 270361) (lf 270361)) (node (lf 499745) (lf 9298140911126400680014) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 6272532570977943535624) (lf 16980353243) (lf 16980353243)) (node (lf 3162407) (lf 7919747092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476770955) (lf 3375473) (lf 90167873224740) (lf 11476770955)) (node (lf 33538124898341) (lf 9150341752166807830558) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053962173398212746) (lf 747686058359308302) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15772246187) (lf 9224011624975863758860) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198828687) (lf 6346391609265000529936) (lf 1098987168649347142) (lf 113811198828687)) (node (lf 12550856885) (lf 9372026945722454507560) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 747687700647411745) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259515448) (lf 9224470992137856385036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008792731) (lf 9371873810140984098832) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845889723) (lf 8855364996966898057270) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 945864784204152902) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 747682203089190932) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 7895918118056491204636) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 9372081016405773746266) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 6051225685288554807304) (lf 6375989279) (lf 6375989279)) (node (lf 3440941) (lf 7453232287984164061210) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 1138821) (lf 3359031) (lf 9224119719063502241818) (lf 1138821)) (node (lf 98967322140804) (lf 9371657643955939688476) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105505) (lf 88521021857818) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 7748326140072920563720) (lf 14967070879) (lf 14967070879))) (node (node (lf 11476885643) (lf 3506545) (lf 7305676356389798494246) (lf 11476885643)) (node (lf 97318390292645) (lf 7379481342685233922078) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094493458444) (lf 891790796242821134) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 891789696731086860) (lf 16980517069) (lf 16980517069))) (node (node (lf 7600842271574581174406) (lf 7379409277394614468624) (lf 9224317903835385970762) (lf 7600842271574581174406)) (node (lf 16241836212) (lf 9371729710346070769708) (lf 16241836212) (lf 16241836212)) (node (lf 16174948497) (lf 891802896977936420) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410180837560) (lf 909805195020632078) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102815008776331) (lf 9298122862643030704144) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001260044443) (lf 9298113876334496874550) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626206978075) (lf 1098987169387544646) (lf 67626206978075) (lf 67626206978075)) (node (lf 3547567) (lf 84669777526804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9002920919765170602010) (lf 9597689991)) (node (lf 1035927981531652230) (lf 8855220867485170778140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 765700456466169864) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827033) (lf 7748380183268449107976) (lf 1827033) (lf 1827033))) (node (node (lf 95117487743115) (lf 3244411) (lf 9224281855247157641254) (lf 95117487743115)) (node (lf 61026184060967) (lf 8043618172535514284062) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679501) (lf 1125988427059118094) (lf 1679501) (lf 1679501)) (node (lf 1648386740299874350) (lf 9224065668171392303116) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 6493974569610265067656) (lf 7822176171160722800656) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1396149973103861798) (lf 7600896323561772761134) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 102762974726248130400632852) (lf 765703198936973345) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372076526007534436538) (lf 7305649321597894688782) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 33537050976269) (lf 8043483061248158040088) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 9371909862027747311674) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 141301337931858) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440913) (lf 91266847391764) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 7748380198661611896868) (lf 40134926082057)) (node (lf 12416524455) (lf 9371783744745506291740) (lf 12416524455) (lf 12416524455)) (node (lf 12101460473106039095304) (lf 725164211797442572) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990891) (lf 9224263824355973709832) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 5829855753602429288464) (lf 9224263843047671382058) (lf 7526974222789667537028)) (node (lf 855780697969082534) (lf 8855419026968287068190) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 114912858300615) (lf 141303619682324) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 9224119711366920847372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429659271) (lf 8855220860888101011472) (lf 14429659271) (lf 14429659271)) (node (lf 8120639529) (lf 8855392014166615818286) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907527) (lf 1125991174965772326) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243728959) (lf 7748398200965493506062) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10551960982613844549646) (lf 8043537104443686584344) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325087) (lf 9372026965513663807564) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 6051162634893771505672) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 1126008766681628692) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 891802894092255268) (lf 110511187435657)) (node (lf 102815948431499) (lf 9150566931048665137180) (lf 102815948431499) (lf 102815948431499)) (node (lf 181424653697099) (lf 141296640311308) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711753897) (lf 639588114242846732) (lf 16711753897) (lf 16711753897))) (node (node (lf 113809185431691) (lf 6420169578360718196752) (lf 7748542346939895201862) (lf 113809185431691)) (node (lf 11879702701) (lf 7600959370658021179432) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1157536165243994138) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 9002920912068589207564) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14563877001) (lf 7822320286348798918672) (lf 14563877001) (lf 14563877001)) (node (lf 67624193450027) (lf 8043618184630142189620) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 1098971775351734305) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 945833994456023054) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 9372026936926361485336) (lf 1319057) (lf 1319057)) (node (lf 1056817) (lf 9372081009808703979598) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 9002650693891923230728) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 6125057707475405668378) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 765696606430642202) (lf 872488965)) (node (lf 161631296618535) (lf 8043537106642709839900) (lf 161631296618535) (lf 161631296618535)) (node (lf 14295834757) (lf 725156514947497992) (lf 14295834757) (lf 14295834757)) (node (lf 17114587343) (lf 9224065665972369047560) (lf 17114587343) (lf 17114587343))) (node (node (lf 1155085) (lf 3277175) (lf 9002776811174164250662) (lf 1155085)) (node (lf 11611234469) (lf 9150368773764572102686) (lf 11611234469) (lf 11611234469)) (node (lf 14027432139) (lf 1157536164438687758) (lf 14027432139) (lf 14027432139)) (node (lf 138554573144268) (lf 1098955282677137420) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 26939175854093) (lf 7895918111459421437968) (lf 1098989367672602698) (lf 26939175854093)) (node (lf 33538661720085) (lf 8043708252224643252268) (lf 33538661720085) (lf 33538661720085)) (node (lf 185823237144659) (lf 1157536165915082788) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 78073244581902) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759242) (lf 9372026932528314974224) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 1157562556476244038) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 747687700647411732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3539273) (lf 9002956948562189631514) (lf 1171591)) (node (lf 26940786663433) (lf 8043591149838238384156) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023060679) (lf 909815644542287880) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 9224119709167897591816) (lf 1810649) (lf 1810649))) (node (node (lf 112711552835723) (lf 3375485) (lf 9224317884044176670758) (lf 112711552835723)) (node (lf 61026049810447) (lf 9371783745845017919518) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806791) (lf 91270269943828) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577380161132323012656) (lf 7453223273088327909388) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252833928) (lf 9297915697060171284496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515703) (lf 9297996778346138517550) (lf 1515703) (lf 1515703)) (node (lf 14832804051) (lf 1157533967026012198) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025499227619388) (lf 738668412133474318) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914386186381) (lf 6198817661073102192664) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091053) (lf 9371927876426256826426) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 141303619682414) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178773) (lf 891806189405683732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152083657170948) (lf 3342675) (lf 9224119724561060380708) (lf 9740205152083657170948)) (node (lf 12416524453) (lf 8043699236229295472668) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 1157516373094875148) (lf 1646791) (lf 1646791)) (node (lf 1892551) (lf 909801899438981128) (lf 1892551) (lf 1892551))) (node (node (lf 7527046286980976582788) (lf 6641512492847125954576) (lf 909820591136653354) (lf 7527046286980976582788)) (node (lf 855780147877691534) (lf 9298239963929923944478) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 113813078204559) (lf 738678859909857306) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 765688909849247756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905031) (lf 7600869285471334072336) (lf 14429905031) (lf 14429905031)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 891806193365336106) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754603163870) (lf 9224137726864941989902) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 122608365592731) (lf 8855220865286147522584) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325175) (lf 8043744299713359953998) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 7453115184498247565320) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 111058593857556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379382255801213173892) (lf 3457381) (lf 9002920925262728740900) (lf 7379382255801213173892)) (node (lf 837765199746654346) (lf 9372026939125384740892) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455051) (lf 1157562552583929868) (lf 113813212455051) (lf 113813212455051)) (node (lf 136354878521512) (lf 6272532573176966791180) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 113810124972175) (lf 7600761199080276983824) (lf 9224281872839343685702) (lf 113810124972175)) (node (lf 11879686313) (lf 8855364989270316662824) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 141297579835418) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 9002956940865608237068) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 7600977371862391160848) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107371) (lf 9372026952319524274228) (lf 12685107371) (lf 12685107371)) (node (lf 14564384969) (lf 141298653642794) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 1098956382189502478) (lf 3227907) (lf 3227907))) (node (node (lf 3020234789) (lf 6420178592157042720796) (lf 3020234789) (lf 3020234789)) (node (lf 1564849) (lf 9298140915524447191126) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 891787497707831304) (lf 6376087631) (lf 6376087631)) (node (lf 3522857) (lf 7748371185964799000602) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 2483134469) (lf 3522881) (lf 7453376403172240179226) (lf 2483134469)) (node (lf 96218610196615) (lf 6862963500321660567580) (lf 96218610196615) (lf 96218610196615)) (node (lf 13691846788) (lf 1157503178686709768) (lf 13691846788) (lf 13691846788)) (node (lf 778329) (lf 7453223270889304653832) (lf 778329) (lf 778329))) (node (node (lf 42333143965709) (lf 3424633) (lf 891803993067012134) (lf 42333143965709)) (node (lf 11879686285) (lf 7600869293167915466782) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 1157540562485264398) (lf 13758980237) (lf 13758980237)) (node (lf 138554572898476) (lf 6125012663782550487052) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 82209907429036952849072140) (lf 9297870661063897497616) (lf 115456640663634) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 9372026947921477763116) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 90168611422244) (lf 119861130461395) (lf 119861130461395)) (node (lf 1702428837122097210) (lf 7305604285601620901902) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 981886983952621706) (lf 6346382606463792283672) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107765) (lf 9371864826031473524794) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 111058056986657) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244301) (lf 945846087204503572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3293515) (lf 84670315085850) (lf 1630343)) (node (lf 10920724719606218129416) (lf 9297978754052024352796) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 963883583378350214) (lf 141296371875848) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777873) (lf 765686710825992200) (lf 1777873) (lf 1777873))) (node (node (lf 95118293082253) (lf 3473789) (lf 1098969576463302694) (lf 95118293082253)) (node (lf 97318524510375) (lf 7822347315643144585246) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556295) (lf 141298653020180) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 9224110704167666089996) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801155093) (lf 7600833256674315042832) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499303) (lf 9371864819434403758126) (lf 1499303) (lf 1499303)) (node (lf 16443482325) (lf 1157540564095877158) (lf 16443482325) (lf 16443482325)) (node (lf 16980599029) (lf 7453232281387094294542) (lf 16980599029) (lf 16980599029))) (node (node (lf 990895282853224602) (lf 6862900447727854010392) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341883) (lf 9298086864632337252424) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 134151224082548) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 1098971775351734292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3490133) (lf 765702103988781092) (lf 110511187370119)) (node (lf 1400875) (lf 8855364982673246896156) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 891789696731193356) (lf 1712329) (lf 1712329)) (node (lf 16175128777) (lf 945830696458010632) (lf 16175128777) (lf 16175128777))) (node (node (lf 43433863553039) (lf 7822104113566684741648) (lf 945849388155682858) (lf 43433863553039)) (node (lf 3288719377) (lf 7600842277067709333544) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 765696601867165722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 7453376395475658784780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959230598) (lf 9371765723749927010320) (lf 117659959230598) (lf 117659959230598)) (node (lf 16711622837) (lf 9371927869829187059758) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176198) (lf 1157536166317735978) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105473) (lf 9002902898769591320590) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 7822320290746845429784) (lf 1318945) (lf 1318945)) (node (lf 9371806279240076607646) (lf 9371909873022863589454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369885) (lf 639585915219591176) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 115456640434196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793767399556) (lf 3285391) (lf 945846089620799524) (lf 7379454317793767399556)) (node (lf 1053944579064422538) (lf 7822176178857304195102) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 981897982156300426) (lf 1157509776159227918) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1925291) (lf 639588120282644492) (lf 1925291) (lf 1925291))) (node (node (lf 113811198697611) (lf 9297861653864642740240) (lf 9224317901636362715206) (lf 113811198697611)) (node (lf 16174686377) (lf 9298113868637915480104) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 141297579900954) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 76973733691404) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1270064574955225115) (lf 8043708236831480463376) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393243) (lf 9371864823832450269238) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 909835981346619425) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 9224470993237368012814) (lf 3293443) (lf 3293443))) (node (node (lf 10773132750418941878276) (lf 7526983236581629083676) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1548465) (lf 9372081014206750490710) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1098953083653881864) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 9224110711864247484442) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1122437) (lf 3227975) (lf 891797396534116378) (lf 1122437)) (node (lf 819750800968704134) (lf 9371720694350722990108) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 738678858701897736) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 9224110701968642834440) (lf 729121) (lf 729121))) (node (node (lf 9887797112474236461060) (lf 3539321) (lf 7748542329347709157414) (lf 9887797112474236461060)) (node (lf 6936768500368374268044) (lf 9371765731446508404766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712333) (lf 1098966829294845966) (lf 1712333) (lf 1712333)) (node (lf 69826438094895) (lf 7748326142271943819276) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015053) (lf 6641584550441164013584) (lf 1126015363751788626) (lf 97316511015053)) (node (lf 1098981675520925860) (lf 7896026214343152943150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 1125990074983677985) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501134042) (lf 9002704740385986658318) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 51129237069845) (lf 7379400274593406222360) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 9371873833230728282170) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 1157559258209747018) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 765703198936973332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134925950981) (lf 3490125) (lf 1125984577426210842) (lf 40134925950981)) (node (lf 11342766245) (lf 8043618171436002656284) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 639588115115261964) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 7453376393276635529224) (lf 1712289) (lf 1712289))) (node (node (lf 112710479093893) (lf 3383707) (lf 7748524317148222898218) (lf 112710479093893)) (node (lf 96218744414351) (lf 9150512888952648220702) (lf 96218744414351) (lf 96218744414351)) (node (lf 61029271330887) (lf 111061479538708) (lf 61029271330887) (lf 61029271330887)) (node (lf 2056435) (lf 7748380185467472363532) (lf 2056435) (lf 2056435))) (node (node (lf 10182981059645553180693) (lf 7600842263873569800208) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 91270270599206) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664395965) (lf 747675611388231694) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 34636696870927) (lf 8855148807692109463576) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 9372026963314640552008) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 141304022384758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 945864778902454292) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 7453376408669798318116) (lf 92919001325701)) (node (lf 163831125213227) (lf 8855392004271011168284) (lf 163831125213227) (lf 163831125213227)) (node (lf 1646729) (lf 1157536164304470028) (lf 1646729) (lf 1646729)) (node (lf 15503794345) (lf 1125974681821495304) (lf 15503794345) (lf 15503794345))) (node (node (lf 1216014783430656015) (lf 9297843639466133225488) (lf 1125993373519167530) (lf 1216014783430656015)) (node (lf 7583703085) (lf 8855256902879259574312) (lf 7583703085) (lf 7583703085)) (node (lf 999912930287337614) (lf 891801247240732698) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863572) (lf 891789699952721932) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 48929945329673) (lf 9297996761853464100880) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1157540564364312618) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 909805197436993550) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 8855364980474223640600) (lf 270353) (lf 270353)) (node (lf 466993) (lf 9371927887421373104206) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 7305550239107557474312) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 137447141654548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624254603) (lf 3408241) (lf 1125990074984284196) (lf 13624254603)) (node (lf 24741897609229) (lf 9297915704756752678942) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1157516373229092878) (lf 1679437) (lf 1679437)) (node (lf 16175161549) (lf 693631310173995020) (lf 16175161549) (lf 16175161549))) (node (node (lf 6420178585566483398790) (lf 6420178585559972954128) (lf 9224471024023693590598) (lf 6420178585566483398790)) (node (lf 16308953269) (lf 9372080988917983051816) (lf 16308953269) (lf 16308953269)) (node (lf 14027432137) (lf 747687708901818404) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710125068344) (lf 738668406630416398) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194837147) (lf 8043735258429244735504) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610971) (lf 9150512902146787754038) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 1157540566243360838) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 765696601867108372) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499013) (lf 8043492070646436053020) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 9372063014101892137072) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 6125012661583527231496) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 7748380193164053757978) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1138823) (lf 3522871) (lf 7305676349792728727578) (lf 1138823)) (node (lf 98967590576260) (lf 6862945485923151052828) (lf 98967590576260) (lf 98967590576260)) (node (lf 9445588753034933305504) (lf 91270270689318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 693629116787933192) (lf 14967038159) (lf 14967038159))) (node (node (lf 13624369291) (lf 3539313) (lf 7453250308979743342630) (lf 13624369291)) (node (lf 11879686315) (lf 7600842271570151194654) (lf 11879686315) (lf 11879686315)) (node (lf 12249052440094493458444) (lf 891801246435426318) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517037) (lf 909804095509004300) (lf 16980517037) (lf 16980517037))) (node (node (lf 7600842271574514024582) (lf 7526983229984559317008) (lf 1098989367538335818) (lf 7600842271574514024582)) (node (lf 16241868980) (lf 9371765739143089799212) (lf 16241868980) (lf 16241868980)) (node (lf 1728595) (lf 891802894830452772) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 945833992576466958) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820747) (lf 9298140877041540218896) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150619963546) (lf 9371900852629469298742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909905995) (lf 1157559257941311558) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 1098962979258581012) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 3424585) (lf 909811795043631130) (lf 1122439)) (node (lf 1384489) (lf 9297942725255005323292) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 1157518571849728008) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 747672312316477448) (lf 1827025) (lf 1827025))) (node (node (lf 112709673787531) (lf 3277179) (lf 945847188595556390) (lf 112709673787531)) (node (lf 34637770743847) (lf 8855274911780210950174) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 1157562552718147598) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6125057699778824273932) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 8043537100045640073232) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1396180759832100919) (lf 7896044228741662457902) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 12544308438262711230484) (lf 765703206922960934) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2072701) (lf 7453223274187839537166) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 8855139800492854706200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 8855419042361449857082) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 141301337997394) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 1098969576328445972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061028098951421956) (lf 3227987) (lf 747687705479266340) (lf 9740061028098951421956)) (node (lf 11342766217) (lf 7527172387765978988572) (lf 11342766217) (lf 11342766217)) (node (lf 1477229061658451976) (lf 738678858970333196) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16242262246) (lf 7748542312855034740744) (lf 16242262246) (lf 16242262246))) (node (node (lf 7527046280383705464964) (lf 6198790635077291409424) (lf 7748542331546732412970) (lf 7527046280383705464964)) (node (lf 792729753094504590) (lf 9150566932148176764958) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912858300559) (lf 10805493780) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 7305676342096147333132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905049) (lf 9150368766067990708240) (lf 14429905049) (lf 14429905049)) (node (lf 8120639513) (lf 9298113871936450363438) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1157562554328760358) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 765690009360875534) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579279) (lf 8855193843688383250456) (lf 10671579279) (lf 10671579279)) (node (lf 17114325179) (lf 9372062994310682837068) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 6124949611188743929864) (lf 8389369947) (lf 8389369947)) (node (lf 3375389) (lf 945866977925742612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 9224263839749136498724) (lf 110512261177481)) (node (lf 102816082649227) (lf 9298140883638609985564) (lf 102816082649227) (lf 102816082649227)) (node (lf 181425459003467) (lf 1157559254048997388) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549855944) (lf 5682236762817187397644) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 96216999387271) (lf 6641530507245635469328) (lf 909835983762571334) (lf 96216999387271)) (node (lf 11879702697) (lf 8855337967672552390696) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 945844442769276954) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 909804098462236684) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972878685320454280) (lf 8043681215233716191248) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67624193450011) (lf 9371864822732938641460) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 1157559256062263338) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 9002956941965119864846) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 9372080980121890029592) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 9298239993616737894484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 738665108095533064) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 6272631660065350516762) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 9002776804577094483994) (lf 1409359877)) (node (lf 161631833489447) (lf 9297915703657241051164) (lf 161631833489447) (lf 161631833489447)) (node (lf 14295867525) (lf 1157502079175065608) (lf 14295867525) (lf 14295867525)) (node (lf 14966972575) (lf 6125057697579801018376) (lf 14966972575) (lf 14966972575))) (node (node (lf 24740152582149) (lf 3309943) (lf 9224137740059081523238) (lf 24740152582149)) (node (lf 12684992683) (lf 9297942726354516951070) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082829) (lf 945833992576573454) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573144236) (lf 76973732954124) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 26939175854089) (lf 8043492064049366286352) (lf 9224471026222716846154) (lf 26939175854089)) (node (lf 64324987297813) (lf 8855364991469339918380) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505580115) (lf 945846087204503585) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 1125977980355641358) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981871590655615114) (lf 9372080975723843518480) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107771) (lf 9372080996614564446262) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 945866977925742625) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293449) (lf 765702099425329172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 945840592062660634) (lf 11208351879)) (node (lf 31338833174537) (lf 7600878299267658596380) (lf 31338833174537) (lf 31338833174537)) (node (lf 127007083520135) (lf 1157536164036034568) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810641) (lf 7305676339897124077576) (lf 1810641) (lf 1810641))) (node (node (lf 86321394720901) (lf 3391869) (lf 1098969576329035814) (lf 86321394720901)) (node (lf 34637770711055) (lf 8855337962174994251806) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 141298384551956) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657395039200477232) (lf 7748371178268217606156) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 15944596496389) (lf 9371702673355143708688) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639143) (lf 9371783754641110941742) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 909818394999078950) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 9224110705267177717774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 6346391613663047041048) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 10805493870) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227925) (lf 909820588183601172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 7305676355290286866468) (lf 84122371432583)) (node (lf 11342749833) (lf 9371864809538799108124) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 765688905285771276) (lf 13490512009) (lf 13490512009)) (node (lf 1892519) (lf 9224281838754483224584) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 6862873421732043227152) (lf 9224281857446180896810) (lf 1171471)) (node (lf 1450033) (lf 9372026940224896368670) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 738675009941438490) (lf 122609439694991) (lf 122609439694991)) (node (lf 7852433461) (lf 9002776796880513089548) (lf 7852433461) (lf 7852433461))) (node (node (lf 100066162573446) (lf 8043591143241168617488) (lf 100066162573446) (lf 100066162573446)) (node (lf 16711622839) (lf 9298122879135705120814) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 1157533967294447658) (lf 14967038163) (lf 14967038163)) (node (lf 140754603163838) (lf 7453376396575170412558) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 12819095695) (lf 8855256894083166552088) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 8855401038958056620110) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 7748263089678137262088) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 1126010965704917012) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 909817292601770020) (lf 7379454313395251101828)) (node (lf 1053944579064430763) (lf 9372080982320913285148) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410282221707) (lf 88520215658510) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549610152) (lf 7305550241306580729868) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 113811198713999) (lf 7822122127965194256400) (lf 945864780781600838) (lf 113811198713999)) (node (lf 11879686289) (lf 9298086847040151207976) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 1098966830100152346) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 945832895481266188) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 50031738724379) (lf 9371864802941729341456) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107355) (lf 9372080995515052818484) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 1125993373518610465) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 78073245319182) (lf 3252619) (lf 3252619))) (node (node (lf 3557105701) (lf 6641539521041959993372) (lf 3557105701) (lf 3557105701)) (node (lf 1564833) (lf 9371927891819419615318) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 909801896485748744) (lf 8523604059) (lf 8523604059)) (node (lf 3195179) (lf 738675008666370074) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 2483200005) (lf 3547567) (lf 7748524308352129875994) (lf 2483200005)) (node (lf 127005875314855) (lf 7379472334386467536924) (lf 127005875314855) (lf 127005875314855)) (node (lf 14228717700) (lf 88519813005320) (lf 14228717700) (lf 14228717700)) (node (lf 778273) (lf 7748371176069194350600) (lf 778273) (lf 778273))) (node (node (lf 42334217707533) (lf 3449251) (lf 9002902911963730853926) (lf 42334217707533)) (node (lf 12684992677) (lf 8043591150937750011934) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 78072707817486) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574799) (lf 6272586616372495335436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 9371657637358869921808) (lf 1126015363751723090) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 9372080991117006307372) (lf 12685058213) (lf 12685058213)) (node (lf 133055269994707) (lf 141298250924068) (lf 133055269994707) (lf 133055269994707)) (node (lf 1702429936633724986) (lf 7453178238191565750286) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7896134307331279798330) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 111061479833674) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293453) (lf 90167335747604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 1125984577426145306) (lf 13356032135)) (node (lf 97318121824421) (lf 9371765730346996776988) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035941177416278150) (lf 1157559253780561928) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105561) (lf 9002776794681489833992) (lf 2105561) (lf 2105561))) (node (node (lf 112710479126669) (lf 3506557) (lf 9224471006431507546150) (lf 112710479126669)) (node (lf 97318524510351) (lf 7896134291938117009438) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 108856349040660) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 6272640659568023879692) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509573) (lf 9371720687753653223440) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819292327) (lf 7822347324439237607470) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269854716114) (lf 91270270533670) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980598973) (lf 7748380186566983991310) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414157133615939724) (lf 7379409281792660979736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 141303619698804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 93466407550996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432581) (lf 3539285) (lf 9002776810074652622884) (lf 84122371432581)) (node (lf 32438747504683) (lf 9371873816738053865500) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 891801246301208588) (lf 14027399305) (lf 14027399305)) (node (lf 16175128745) (lf 9224317867551502254088) (lf 16175128745) (lf 16175128745))) (node (node (lf 43433863667727) (lf 7895891089861657165840) (lf 9224317886243199926314) (lf 43433863667727)) (node (lf 7583703087) (lf 7822203205952626606120) (lf 7583703087) (lf 7583703087)) (node (lf 936862535504150670) (lf 765700457674129434) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028021) (lf 7748524300655548481548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279750) (lf 7600896307069098344464) (lf 117659959279750) (lf 117659959279750)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 945849385739436065) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 891790799464349710) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 8855337958876459368472) (lf 270367) (lf 270367)) (node (lf 516145) (lf 8855419053356566134862) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 6051171642093026263048) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 1126015363751493652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597722763) (lf 3309935) (lf 9224317882944665042980) (lf 9597722763)) (node (lf 1417261) (lf 8043537107742221467678) (lf 1417261) (lf 1417261)) (node (lf 1053955576194228362) (lf 738668406630522894) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16846250187) (lf 9002650696090946486284) (lf 16846250187) (lf 16846250187))) (node (node (lf 96217938911367) (lf 9371648630159615164432) (lf 1098987168515080262) (lf 96217938911367)) (node (lf 16174686353) (lf 9371927866530652176424) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 1125988427864424474) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 1125976880844750860) (lf 2039929) (lf 2039929))) (node (node (lf 1270064576834273307) (lf 9150512881256066826256) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325099) (lf 7822347328837284118582) (lf 12819325099) (lf 12819325099)) (node (lf 14564368537) (lf 909835987185123398) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 1125977980356444174) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 7600770212876601507868) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 9372026973210245202010) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 74774709698568) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 6272640667264605274138) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 11074117765) (lf 3260743) (lf 9224263834251578359834) (lf 11074117765)) (node (lf 1035927981531660455) (lf 7527055294175667142684) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 747686057956655112) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 663585) (lf 6272640657369000624136) (lf 663585) (lf 663585))) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 909818391576526886) (lf 9887797121270329483268)) (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 1157559254183215118) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740367253582) (lf 693631315811188748) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 97316511015049) (lf 6862945479326081286160) (lf 134148338385006) (lf 97316511015049)) (node (lf 1499191) (lf 8855256906177794457646) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 1125990077601628196) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372081034555501134010) (lf 693632415859687438) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 33537051025421) (lf 7526974227183351070744) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 141300801126474) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293455) (lf 891803990382395412) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 6272640672762163413028) (lf 22541666230281)) (node (lf 97318121824393) (lf 8855274910680699322396) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 725157614727577612) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445732885817342951584) (lf 7748524298456525225992) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835717) (lf 3506559) (lf 891806192090267690) (lf 112711552835717)) (node (lf 105015105904783) (lf 9371873817837565493278) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197523471) (lf 115459526115348) (lf 61028197523471) (lf 61028197523471)) (node (lf 1990867) (lf 747674511339733004) (lf 1990867) (lf 1990867))) (node (node (lf 10182981059645553156100) (lf 7822203192758487072784) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 141298385207334) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345000124) (lf 9224119712466432475150) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915343) (lf 9150296712871999160344) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 9372081006510169096264) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 5239505895649074839560) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 108859033698324) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110511187370117) (lf 3375457) (lf 7748524313849688014884) (lf 110511187370117)) (node (lf 163831125229611) (lf 9371900838335818137628) (lf 163831125229611) (lf 163831125229611)) (node (lf 1663051) (lf 945844441829752844) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 1098953083788886024) (lf 16712081609) (lf 16712081609))) (node (node (lf 1216014783430770703) (lf 9371630615761105649680) (lf 1098971775486558250) (lf 1216014783430770703)) (node (lf 3288670225) (lf 9297978760649094119464) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 891797397272313882) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863540) (lf 9224263826554996965388) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028833030774804) (lf 9371783738148436525072) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67624059232299) (lf 9372062977818008420398) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385289) (lf 93465870680097) (lf 5973385289) (lf 5973385289)) (node (lf 2105599) (lf 9002920913168100835342) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 8855401009271242670104) (lf 1319071) (lf 1319071)) (node (lf 466977) (lf 9298239990318203011150) (lf 466977) (lf 466977)) (node (lf 14832804045) (lf 7453124191697502322696) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 134148338384916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10403045515) (lf 3441009) (lf 1098968476951674916) (lf 10403045515)) (node (lf 11068316686594672508964) (lf 6420241643651337650206) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 44535388921869) (lf 765690004797399054) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175161517) (lf 738667307118788620) (lf 16175161517) (lf 16175161517))) (node (node (lf 7600770206283894702214) (lf 6641539514444890226704) (lf 945866979804856394) (lf 7600770206283894702214)) (node (lf 16308986039) (lf 7527055302971760164908) (lf 16308986039) (lf 16308986039)) (node (lf 14027432081) (lf 765702099425329185) (lf 14027432081) (lf 14027432081)) (node (lf 16712114393) (lf 747675606019375118) (lf 16712114393) (lf 16712114393))) (node (node (lf 102814874558603) (lf 8855391997673941401616) (lf 102814874558603) (lf 102814874558603)) (node (lf 12550758555) (lf 9298086854736732602422) (lf 12550758555) (lf 12550758555)) (node (lf 1794139) (lf 108859033698337) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 891797393312530452) (lf 3449251) (lf 3449251))) (node (node (lf 810742502202318980) (lf 8855148809891132719132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105529) (lf 9372081028500401651824) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 6272586614173472079880) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 747682207921127450) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p38700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b745c386c51a311fc63af8765171618ec314840307e20b2426c8b230d362e023b7c75f07f218c420281b9146e18ec3148c67198a066467892691a32008c3b78c370012361c03f8087193e13546ce84b717011dbe662875f07f218c420281b9146e49a468c802318ce359c009863b0c6e100c93789d102662e1c00085370eda1afc3b783090fe20d7412e82770126080c4aa8051025949a63af83f90c6210140dc8a3718ce33140cc8cf10c6e49a493789d102662e1c29b837f24e31afc184526f8c6e10141ff802702cd49a61ff83f924d202140048023063a499a936c631080a0fe40dc526b837228da934ccf118ce1d7c31883f9080a06dc51b8199198930de3af8631080a0ffc1fc81b9146e30dc0048023063a3464933c37f060134666b38c670ebe100c1fc92691a3130de633875f0c76101420183f924ce021403f8651025230dc11189550476024c14e8b06a4d30a7413e8b06a4cf34ec3af840307e2021403f8d67193e0b0c1548b22986f327c3af863b080a100c61b812b02162552897c6bb225d499635e83830611498e6c684b51b65498603f8194a4bf144492ec001109221d43b8525b8706063244fc1c7031d1f6e02587db0f13227c3c45259800a18c420283f9031e46d605781b8a25f1d843af912f0e391f963f291b50849495e2a8843aa4ab01fc00452538b22143a928c7650ec2493e33a868ca49b1d7c306863ea4970f140c281d294370bb40fb8252942b28541c7838b1435285650a8399148517ae3ad855b0bd61882924c62909b5491e1f8862903a505fe0bf8008a48b0a64101524380f2031a920c1e10369219e31088670a4d48fe0f083a10782101a914d2290b7148f606a80d3136148ee35a8646a473206c21252378ae614da911c4f7244548962b98418a447180491a9225244615cc31f52358bae176420c523388d61352918c9b901a2272a917c80d07cd48b63fb91b5084548ae154820ca44b13dc912863ea453145428b86bb0b79489e2498478a44b112c26a522388d61062910c42b0011487e03c80c2a43b1e14435521b8efe225290cc1e10bce03040db486790c2213e458884e907b1e0c43386208fff174414184890ffe21a441e48bb917a22ea90bd0770b2641c2401c8b110051f0644587c0a42b19c434952138d7a0c22908c9c10d8e26fa624c6710d21311e6248c47080d483e17683a503ee0a72691cd1f1a46101a906c6790c8d482e1d282ed080d48263388646995f32b46578406a40f349c6948406a40b01f424a80c4a407193c3235201801e3e4a65accb3196a101a8ffc46522b209723cdc79b114620ba8fec46723f7469442351f98f8a47de42e88a8a3eb47ac40e51f3801e003474751f1a25220ba8f7c0df23db1f7c8f5c88b0f3947a614f91e28e9719ec23d45f58eae17d43a551e78846479640d876b105e11928f1c67923c5202645e8808a3c70e0413a51e18f3a1dbc3ef820ca3bf1d7435691dd87ce22044418810a3b7211c452c88b114947662268432a3af01ec14580c2a3ab1ae477c51d3a2b2119a8a2c2a9228a096a8e8c7650ec21d7c5f2869917bd473e15582b1190547362ca91aaa39718ec2028403017204a28d7d1af0845472642e88208ef71f94288877b1099471e154825ea38b004c8e1d191000247068b587c0a2ef01dc8bb51bf8ef61fda8dec7f50eef00043bb8774a37711a48ac825ea3731dec3f251b78fca109c8dac77b104546ce451879aa3631d943b186670cd210f41138423041a46be410885d0fc546b640d876b105e11a28d5c5432353109c28891a79036228c42251a5911620c28cfc7610ebe19c48cf86bd0e39468e29b8b86a343113421c47d98ef61f628cfc6310c5244bc2dc867122f9467635e8646a337008424a8418a3330a743475197892a1a328cac199002602828c3c7650ec2461a8c9c199002605dc09f87bd0f5b227c3d65191833205da8c7c69d0d322dea8c6c85d1095462e130868ea31321d44245187851a1a3a8c2c7650ec2460e235868ca3031134333517f8556096a8bec7650ec2124c346517b856208428bccdb1096a36228bbc021001144be33887610ebe1aec38f85af070244ba8bac199002604fa8b9c64d09a51f5644f87d48f27227c3c951718eca1d84346516f88ce45b6000883122d7222c3b6516380a604aa897c35d0afe1d943b0912f1ac6458c3465169823600948b3c0770201458e6cd87650ec211f423388350eee1fd412e915f84ee1a3a897c6470eca1d84346847d0afe0d741f8820908060b148af876f0fbe20748b1857f08fa44943fa8777106a119c3268d9f05561d943b1875f1af244bc10682270cde10f421286eb22cb1bb45af516386ba457c3b7881d0fbe18ec3148d550c9a134c6a784b5084e108c21e87650ec61d7c6b6866f044e083c37691618dd62f8a8afc7f1106244942338d54a2bb01dc8aa515ba2ae11a28acc7f522af217441a5155806200228a9c4b522a311a48a7c427229b44f4417514b84ee096a8a4c7650ec6199a8a3c05f02cd45163f7876b0fba08328a1c02d001145060cc80a0a27f01dc0128008a27b228c40d513b91161fc289ccced1b36164c6d2513784221dbc3ef51358ec61d8458c8b3f0d8e2d02899cbdd0d322f5a898c5510a3544be155912da24a0844895c7ef2253228c3ee5127896a109a892c2ab04bd) (ReplayFast.packedGroup 6 0x1d7c3b2898d000e000c0de89e503b6023457d803f05be009c63392930efe1e9408c811309ce033c5f0922117194a4e01f875f0ec61d945fe83470ad2076c3db8160a5231edc44b87a490ab165c5fb47838f0621525c6c75f0eca18ec20184050256263431484e709da2f844b7849509a906f693781bc8f0f1e1440341bda51e02343b2875f0ec61d843188629080a002403d807700f201f45c6924714da2b3c94881bd25260a0c0a38bf30bee1e1c0b6816b17ee2ebc2dc82fb0d7e1b7a3e6c2ad1a711e1e3b0875f0eca2ffc1cd85d503b21d541fc83f103521f1c3e587870f061f3445b81c30e5e0ecc3838387175d4a4e3b0875f0eca2ffc1cd85d503b21d54318862907724a4c0d487c70f961e1c3c187cd116e070c39785f10e0e16f45fb529387721d7c3b1876517fa0cf43b08bff073617543aa86310c5205b45fb85bd0e0e467c3978325115a201645e8804837b1d843af876517fe0e6c2ea8405248e2b3c3b18bfd0eaa18c43148cf1193e05b40de8bf70b7a1c1c8cf872f1a7622b419a87870506201419e8324a5231d7c3b28405248e2b3c3b08bff0ec62ff431b86310c521b0436286c717d22db429b86bf2522055c28d833505f616f45d7919f02d6334a948c75f0eca10149238acf0c7618a4289855117ee13540b68be118ea339425b8ce0a51f18dc20283ff0032059a5c6c631080a0fe45c6528d91364a2e43487b8a5130b5c35752879a5a353c1558d82a507020c94152858baa1882941c02f001106ae1cd81aaa5031d943af84eb09c22f821cac6c7072949fe3b287630ec21b74322868e96eb1d943b18b74a4fb49d442f527b8f6e225c43152798f021e9a93bc87b24eb22f43e6527391462222935c079248d49a60528008a347191436e51498c421bf490d88629a332d8434d8be498cf1d943b1866e978f117420a4bc58eca1d8c32782470cd12f0602c805b0cdd2e563c287aa971b01e40da4b8787ce203c3bf88950df92d9e3aa88930df92cd631d84050806019c09649db8eca1d8c327823d0cd125be4ed896f0ec21d9434a8763170e07dc34686410cd1276e4b789db0ec21d9434a875f0ec62f1c5e48b67171a1b1c5c3828d040a08f46d68d670ebe100c1f882c51a760aac59a4b878ec21d945c38694971b1d943b187610dbe19143464a4f8f9222c43da496f8ec61d7c5e38761179225bc3638b8d16cd25be3b087650d2a0a44046875f178a1d5431d862908060fc434686710ce62e5452780b512de077417184f30d5e22143c187a9022a033c16484d9166a03545e04b958ebe1d845e487550c6218a41fc83f103b217541cd8733116e1e0c3e581a902d20e1c2de8b9502de2f0a61bc78111012e363b087650d2a0a641ff83f917131b0418e49db8ec21d9434a87630ebe2f1c5e487550c6e10141ff83f9171202ec527801902ce2e344ed8b670ad20d1c3f886c1003e0c725c6c7630ebe2f1c1a0876117921b1c3aa8637080a0ffc5c480bb149e059c3f8856913b52e263b1875f178e1d845e487550c6e18c420283ff07f22e1c00d81fd16ce059c0dc86c70682276c52785690fe12e1e20183f924a20a725bac66716e71d943b086410d1d2c8e37e8447113220a64418828960f21fc3bf8827088d2b863218304953b01440044a37904e225c43f47ed8f0a1fb24e8d26f001118663b187610d721b722b0c087001102b6056800885070a0c3af8763171a1d943b0868d0ac218624aac5971b251fe617184f30d5d0e561ca87328c3318643b2876105061a34347875f0c6210141fc87f912aa28dc06081b892ab1d7c3b18b8d0eca2e2c3b08b8f0eaa18dc20283ff0baa0e6c39987f1115e0f741a283470efa2b844e8887d02ce1abc03484ef16e51fe63af8763171a1d845c786370c621b0436291a28fe30e6c2ea86fd0e66224c3b5c8b1115d18663b2876105061a34347875f0ec62e345c58b8f0eaa18c420283f90ed62b841a282e10fe21fe437e8893112a1df43bf88af10fe1abc30c84f30e6625541cd80b924d51fe63b2876105061a343af8763171a15862b08565170e10245b947f18ec21d7c3b18b8d0d862e3a3b5c7610ec61dac3b9c6b70a621b723b5c75f0ec62e34113876105062e3c35f864706120d74361864f1a7636dc8978dbb041e1f743f0876b0ee6228444687170dea1dbe2bf85390a351aae35f86468733197432342dd8f0a1eea141c2dd050619143b086750fe21b043af86730eca129434a86ab16e90186030800885bb19d459182838ebe1d8c5c68761171e1b0c3b781e70ebe1d945c58761171e1d540468299160e0b741cc82830ff21ff43be878110fa22d439986190d5d1dbe54e86450c821d7c3b1876517161d845c787550c6210141fc81b9146e17541cd8733115e1df443e876f0dba4524204869516ea07dc2758ae116c70b843574a9d8c8a1d7c3b18b8d0ec22e3c5b186df0d8e2a743b74b8182de1c3467c4a9d8c8a1d943b087f110770a6425286948fe30ffc1fc831d06091aae3af8765171613ac3b08b8f0ba202343b18b8d0eaa18c420283f9107628dc05a80a9017606d44aa81dd05c60c24004818302f649bc5c48a9d13a217c42b4862110ca1e043d38881022a1aac06787f0907717443aa839b0e6622d43c0883b09112c8e3af8763171a1d845c7876508060fe414e868f0d2a190432286670812)) (q (ReplayFast.packedGroup 6 0x100c1fc87730c321f4c2048bc9090a06e40968a6f131e06f401f8b6f15fa120c0874485821a13ac3b0875f0eaa1014318862907f2023493581b514de174c310848508be16e45fd85870b1a33a23e9c7610ebe291430c87550d8210141ff863702ce279c3b18c0112de18c41fc8beb083204cc53781b901561f4a30cc40d0c3129163b0876307fe1d9433786670c86193c36f8a1b16e928a62a1855517e928762778565164527962a881508fa71d8c3b086b90fa61b724c6c01d089e10524b7c1db068e15a40af928d0df924de2ea839b0e66069c45b87cb90d21f2a457c64d0875215642a8a69148a05c450248558f462ab40b68bac901b193432347ff80b604b23e9c40f00111f3e0b88cf88f931d843af84888f6b1d843af86310c5216f42dc86710d761c7a3c2c7850fa51e9e8ee86ae8f4705bc0b58aca8eff193422684368efb19cc8be45eb8ebe17ac51447219a8e334c69485f786d209722f5c7610ebe2d845aa8b81165d156e0b78cf88a4f0da459744e789ce23dc04c893689cf025404b8a1c8227113420b410d8eca1d7c318840507f2044c08681b914d9122633887208907494490743d7810e0ec6339922683571dfc4288526821f1d943b08694821b1d843af876517fe0e6c2ea876317fa1d541ff83f9021a1df4457810f072a1ccc5c48b6c828b00940d5410f821a1df445788390ec21d7c3b28bff0736175408987550c7618c431484050806043c00d81450e621c1c1d8896f0d1a19cc22784d317c24a04241848908c202545fb898d0b7a04a4029925487631d943af876117fe1d8c5fe839b021a1df445785d50eaa1ccc3628be90812051216ac089001106ae0408008828b043c1278c66821f04343be87c90ec21d7c3b28bff0baa0764089876317fa18ec2028403025a26341d886c716da05140d58093162a07dc633875f0eca04343be82d5021e2fa20a2c7650ebe0b545f4863b08061014089812d131a20e43b08bff0baa0514204896f012a13b424443b18eca1d7c086877d115e1d845ff839b0baa1d5439941458ebe1d9420283ff0c6e059c4f2813116da18ec2018113025a26345de8c67028a07dc0498b1485ab1d7c3b288af0ec22ffc1cd85d50ec62ff43aa86c50e6505163af87650c76100c2028113025a263431b83ff181e01040b389e4821f276c3af87650c76100c2028113025a2634086877d10721f243b08bff073617540ec86310c5210244b7809509da06a4626848502d2467c22f8c6d0b7a2152086c7610ebe1d945ff839b03b2044c3b18bfd0c76101420187b5112604345b6810f13ca15a41a3816102be00e4099812d17d2263401f804115f62ef40a281e703ee2c5404982db081225bc27687fe828b1d541ff83f907ad043e089875f0ec61d9431d84050806043c4c6812d00c60194337410f8ebe1d8c3b28bfd021e2fcc0868b6d028a0ec41a282d515f50ec63af8765021a2db40878bf3101a07643b0875f0eca2ffc1cd875511261d8c5fe855b028a0f9c4308637080a0ffc1fc816705aa0ec400d83d7863a1b0437e43b1a4de10141ff863702ce042403789d10ebe1d8c3b28bfd0ab61d845ff85d503b21d5431d862907622b3c2fb83bd0c422d6c27684e712de2f8407a846d089e13521d8c7650ebe18a4202814105060ec41db8baf16b603c492542d5880a0ffc31b8167007249bc3af87630eca2ff42ad88610f461d845ff85d503b21d54034805d177a13c431085eb022e17dc5fb80cf159e491c0c38008828b044c3b2875f0c6e10141ff82df05b60b5457d8b1516b6483c131816700ba2742087c75f0eca20343b08bff073607643b18bfd0eaa050c0a38145159e0a0c19e83b907ce1d7c3b2810d16da1d8c31b840507fe059c08783d7131a018c33743d782261d943af82df05b60b5457d8b1516b6017490782630011043e3b2875f00ca01a44c682df15f5043640687cf0f6a1d843af876517fe0e6c0ec81130ec62ff43aa863b080a100c1a081bd13ca1e9c30a855b17e6050c0a38acf05060ee41f381c5019e04a44c6810f0eca1d7c1eb810d038a050c567410f8ebe1d943b18bfd0f4e15945de855b17e618543da81bd13ca0d0440687cf0ec22ffc1cd81d902261d540a18147159e0a0c1dc83e7038a0b7c0878afb00d2303a3d3c75f0eca1d8c5fe83410ec22ffc3638b66837b0d040ec85690262057a089c7610ebe1d945ff876317fa02340de89e503b615a41a387a716da293c318840507f206d4010811324d51e9e3d383ff07f2276c18e87a70c9e1d7c3b1876517fa06f44f283470ad21d843aa86c10d721bf436e8bc50cce224c3be8839089a10243b0875f0eca2ffc4b785d1022602348bb8b8d09111dce3b187610ee549ae03c80088f6f225c3db4a4f94da175409881ab149e057a924c40500ee49aa3d3c113004200243b287610ebe101420183f100f601dc03c87a70586491c5ad8acf01a2263405380a50d291e9e3b0875f0eca2ffc318862907f20fc403d807700f201f463e919f070e16f46538baf0e1a2fda089c113005a1e063b187650c761014201812b00a601443374113804e00b401a863b171a4924089875f0eca26343b18bfd037a27942b481db011a1d845ff875517c24a4c5ad80d505aa326c6448115097a12d43d38c8d0f021254432896f0ba21882949c40307e2085610a82ca8227) (q (ReplayFast.packedGroup 6 0x18ec314879d0d1a124c23e8d551ac60854641808b09b212ec23288311116211c5c48d73171a359c3b986dd1aba14749294b8d971a1d8c3af810f0d862f8a5c4c6430c821d843af871f03161c7210ac7650ec2190434684931aaa358c3ce840307f211f462986430ebe18ec31483ff07e201fc66c8b891a5219446a784d31ada12d4232883310ea1f0c5d782150e3a0d742bf919119692ebe66c8d550ebe18c43148d730b7a165c3a18bdc971318c41fc84050f3a01fc0db8cd90eca1d84320868d092635546b1862908060fc4104919f058a35cc1c385bd0b2e2e245c6c7431ad92e2603f875f021a17ac42a869b01e62f723cec40307fe0fe41f880770592193c903879d1ad92e0632882c48f3b358c3af863b0c5201f403b80791aaa136464191cf233e12ec5a187431ae501d606f800122d61e72039c075000601ca5bac3ab14392d8e3ae8b6296df0bbc0944b6d88ca2d9e8ab88769647180c3a94b218c12155258bcb2122ca2d3258ac33306120f140a74afb8a0a0bdc0954ad189ea48ca567c01903652b2e27e85d90c7d2ab63ae86ac949f140c0944a458db6178439f4a1d83c206e2073c0e702fd27462038313053922560ab8153004e0d4c0b347e587361cc23e9c61107a61d4a3e4c01d178d1eee2b6860709ee18fa3dcc02d01f91ed6310927d03891eae0ec875925091ea600091c102e51b2e310927b02bd10ae013800882c31d8c3b28668821f058406787610ebe04343b287630eaa101431d86370c62100c1ff83f90d961eac03b807f010206dc53781d9085604b44c782e309e61fe444288690f52045c08a80951792043c0b389e7008204cc5df840917d510ae22e866f0cce093c3209198821f058436587ab00ee310c0878cc50ec21d7c318807f07f210140db8a6f01021d8c600863b0c6e100c1ff812d02ce30644c789e7007e010404a809315fa2efc5e48b170812483c21546cb821e1d843af87631802101431d86370c62100c1ff83f9003a008401181b9025a0c740b38a6f131e2dbc4f38131198a3064365804117d610345df47ab801200b40b047a38fca083a30cc2bd04e908563da87c882c3058422682148ba701ec00441bd889a06f210ac161037b1d943b1864d0ccd05863b0875f080a18ec31b840307fe0584095898f037a059c4f386190ba61d7c3b0863b080610140b0812b131e276c10a4619988630640858c708907008493541bd8ec21d7c0de808d0c76100c20281610256263c3b18c01021a18dc1ff816713ce00843d18bbf0f5600fc57e861918e232ec2418cc28f57058460a8c2b090630d23d1c56909e60b8c0ee80410232111c3c0c7ab102e20b20dec1bd0042101431883f924d606d230cc10f0ec21d7c1ff83f914de04cc0988beb16de102418e81f70199174e08787610ebe101431883ff07f206e418e8a6f02622dba0b0c45d02c1120e3b0875f0c7618a425f84db17c905863af876102c2279c3b187650cde091c031898f042b18ec314840307e208520b0c7610ebe1d8c6008bbf0aca0434277803903b60d1c0b087bb102e20b4223442b96de1b2c5f541bd804e06f210ac4db059610aa0dec0350ebe1d8431d8403080a04ac4c781bd0eca1d8c31483f10cde136c10a842b8ec21d7c5f2810d16c21a6c2e941bd88561d7c3b08483131e100c1f88be5037a00cc16585d38ec21d7c5f28b6101aa326a2c6c88509d721a43d44483880a18ec2019162837b1d843af810d08060fc434d8b6100660b2a087c7610ebe1d8c600810d0eaa1b04087926f13ce076c1a385690dfa225444b87a510fe06f404684830f02263c17184f30d5a0464020803f177e2bf42158be5252613aa215c63b0c5210ac26d4483837a02343b0875f0ec63004360810f24de279c1a387550ad21bf444a889710fe1e940ed810d019e04544c780e701d22d845f282d709ca1a6c356411585c613cc08a41bd8ec21d7c3b18c010d82043c93789e7068e1d542b486fd112a225c3d281db021a101431883ff07f206e453781bd131e0b8c27984830b1a033c0178115022e024c04a8041007e2c5c5e48bbf15fa286c20486e48b1b04343af8761021e06f44c782e30eaa1d8c60086c124de279c1a385690dfa225444b887f09e61ab431d862908060fc401a803309b60b2c68c44eb8d362d82242c1db02c1120e013810e837b101431d8403025a0094094410f821e11740de810f178a1b043b0875f0ec6300408687650eaa18ec314840307e22efc337866709de15943268483090a279c036834702361bf426d82cb112a2f945b088970d360b5c43f86ac890b1d843af810d0c7618a420183f113a2018c03e807b249201dc4c784d305862b445f28b6101a21a6c64d448387f2043c3b287630cde093c3b086670c9a06f43af810d080a18ec318862908060fc40dc8a6f0906279c4e88b75053a0224040808504ca098c26981d317661ed45b08be50f461a6c6764483821e1d8c3b0875f177e00e43608c01021a1d541a38a1c837b043c36087610ebe1d8c600810d0eca1d542418bbf0cde159402e805913ce263c1a381bc89071d843af86c10ec63004086875500be016c4f3898f068e15a40dec6fd112a225c43f87f8821f1d843af8763180210141ff863702ce279c2b483470d821d5437e889b10d21ee40ed8161148a225444b8863112622c441c863b0c62) (ReplayFast.packedGroup 6 0x1a94437c8a310dd2c366d882ab1a7d2c068db821092db03cc08381891601255e20183f1194e255c64d8ca305921d0c4b6875f161a2d0a3b9cdb70ee6369a581cbed0e162fba580c0f3080a18c41fc802d038e002407f91b503192a2632087650ec21a34347847d04ee47fa418c70f0e1a043a236c6310c52100c1fc83f1070e16f423687cf1ae6355466c85971ac62a2432882c5106235b2544cd631aaa1d843af863b0c52353c26984b5128b08545ee870b17b51f3e31886290b7a0fe41f883870f9e368c6cd840307e2193c16288311b3d1f3e32687cf0c6218a42de83f907e20e1c3af863b0806134c4a282150c9e0b148bc8b29165e1d0c5c6494587f20fc41c3840316d20da432782c519ea20c63a189448f9f0fe41f883870c821d943b084030d1a1a3c23e921904ee096c3fa885d106a11945df8b8124c511b631886290b7a0fe41f8838708da35cc6aa8cd90b2e358c5de87cf0e422e623e7c63b0c5245ca390cbbd0ebe47443858bdc88db0a7c1fc83f1070e19043b2876108da1a34347847d243209dc5df883510ba1fd412e8b690556193c390446d8c6218a42de8da319ca366c1b482ab177a34c45f2821484cf008420a42158ec21d7c5cc8b9d0e122e6a079c6430c821d943b0875f01e61c745f480f31712467c5f1883081e7099c10a8be308da021c6cd80f3055a368c06789570806101431d807902520fc4164875f0c521f3c6cf87431686252c4a280d324962a424a2c75f021e2d543868b2e8f9f021c6d180cf0806101431d807902521d943b086310c52062c2db81870ee636743e785eb16821c2c59247cf8ec61d7c08786c316bd11b632087650ec211b434745eb8d2e25140698a8a8ab72c0c34b8b0088db03cc06786410eca1d842ad846d12ad156e5f583f904ce0fc41c3840501e6033c9238403059208543b08631179201f40db8a890bd62d4c2ad879d16822cec3e78b2496a71d846d98b6917c1156e2f587650ab61a5c5a94a8984ce03cc544821497930fe413383f1070e100c07980cf05922f8c10a8d9b011602a45e44beb8c821d943b086310c5216f45f4c46f0d192f8e32087650ec21a3c13380f3042a19043b2876104ee1a3423e8be917c611925f4c0f3097612dc3268d8297c720d442e87f504b62a2615682a90c9e34e249dc403019e0fc4164845f0c6218a41fc83870b7a24ec5448b2517320ab45c64a8988be18c431485bd080a033c92384bb171a2a9406b8b289277117c31886290b7a101406792470ec21d7c5b482ad09761e745a18b4116761f3e38587ce81e724ec5448be300fe020c5f28d31233e03ca5f2c63b0c52294e32884d281e72f8c04180770c62099c1fc807f12762a246728405036e03cc3af862907e20e1c2de8da310aa294c6cd4be392762a2432087650ec23234236c46d0d192a2631d862908be45ca4abc63b0c52136249dc93b12ae020c03f8a89233e20c2544c0831b3601fc672863107f2101403b81b704ce08543af862907e20e1c2de8da3179203c45444bc999ca368c1b486310c5216f45298bc897c32ca43848b2c97931d7c08685eb0d362e725b9c36904be1fbc55dc8a306121f7418f821092af24ec64d8c8d010e31d420292470c620fe403e81b704ce190c32087650ec21d7c1f8868d08de1c74653838710aa1d0c651493b8c821d943b0868f157601dc03c8957233e24ea4abcabb00ee01e463a845f04ce0854318862907f20fc41c385bd194e255c1b4859717312aee13b8267042a190c32087650ec21d7c346847d15762dcc38f871d06ba15fc5e3d1d304b92dce201826707e22dcc5e2c64f05892dce318807f07f2099c1f88387080a06dc3b287610c821a3423e8277177e20d442e87f516e52efe22f86310c5216f42338465171a156e2ad8bbd8d3a1a6c086455b8eca17ac34b8b2b144a1c3c2ad4b8d99da165c6d94b7387f2099c1f88387042a190c12d825d06120cd439082ab16d333b41b48db29577326c55d8465161b12d43268c889577099c10a883510ba1fd412d896da39e24ee3278c7c9063193c69842678ebe190c320876104ce1c7c1328b728d8f24ec4b680d7120d099e0448631010a18a42de84050102491c1fc807b036e100c31d81290ebe13643638ce51b4632346cd883104ce2a2642a8a538e86367a418c7650ebe20c45298d310562251449e86971295294e3af86511af2367c25f874312f520c63b2875f1062034c06a8a8b0d2e2a42363c0890c62021431485bd080a0204923807b080618ec09483f10d8e255c25d84b719da36cc6c185970ca20b2c4a1ca53121e035c4a14a5381a6035454449578ebe100c1f88c9b18ea329c25a8597191219441658ca30e86043434d8b548d8f022431480810c76136431880850b7a101492383f900f606dc20181290ec21d7c3638ced18ca326c6d9859717b6294c5ee897515721c2c04980d117322c341308b3a8d8f022431880850c5216f42028081248e0fe403d81b7080618ec09486c7194e33e45b9826304ca1e74418895702d623b2418c79d01a228840b68b3a8f3b1d943af8abf15761a6454346c7810a19043b1875f07fe0fe43ce85970b2233a43b98cf11062043c5f186c716d2461c18e48318ec21c3c38491d11736099c5a0479d8eca1d843af8bd717b62f7434c870b1676099c5cc42158c8619043b287630ec2)))) (q (q (ReplayFast.packedGroup 6 0x212e31b86290aaa043406786410eca1d8420183f117fa0b0c3e686eb063e212c6518cd919ca45ec3ee88a30fde457c12d484b8dd60c7c314863b021a033c26d80f30c8619043b287630ec21d7c59c8b4b16a22d3c5a686971a72360c6d28211096e1f8c6cd885d08f6212c2bf850b0a3a1b1467ac6dd1b591f363e682a90562358a3e6c7cd1a5133c6154914a99cb34b42a18d3499b335742a18d4e99a744f43f74cc58c821d943b0840307f2465c14e4bfd8c82461c5fe4cbb897612fc6bc4bfd821a033c20183f105962ff263ec5431b512ff631b86290aaa043406780f30c821d943b184050c7618c420183ff04ea478c1bf85bb248e31f418f82fb09b61d2c6338bfd087a19bc1298027085601740a84c678c5218ec06784db1b66360c6cd8ca3096e2e925fec6290c6216ec079863b021a033c26d874b0c861d843b186df17fa34b46bc8d87056212ec89a4bfd8c5218c42dd86370aaa043425f8c6717fa0ac45d14ca39b06150c6d24c7d8c5218c407991e30c8209d41bf85bb0c6e155408686eb18fa0ac46968bfd1a8d31f6314863101e6478c320827506fe16ec08680cf0c76136c6d98d830e9631f44aac4b71b350436327864d02191bbe377895519d11bbe2ca859119c9043608686ef193f1d7c32186410ec22d4e1c0871e8ddf04345a986ee9907109c351887110392f366d2913924bd2e963b0875f17a62f543848bcc974746bc10848a18ec21d7c4508831174a1c245d14be397c6109a5e8cbd1103921c644588709783164c5e64b53978219043b28761231603cc32186410eca1d8c3b083ff07f209cc183802d001207f4346840f16a531d63618d86978331d45e04bfd8ebe2ff469c4c7d9b4a47346764c758c8245f25e0c6290c76134c01680f30eca1d8c202863b080600248bb8bc1020122263b2875f1b62367c6d384b50b222222633c64122fa319c9318da298e31644636d16d08d1319e6de8da919f2368c621c59323552fae202863707fe2faa60cc7430e2d30566768cc3232231925d0c40f0a312c5e23592509607165c2344889a2662cea377cc89194e1d7c31d862908060fc465186ef111232542a182cb1936136c3a1846d177a2d42450c7610ebe2c0c5d04889994e1bbc08680f30c861904318862908060fc428d82cb04ea0dfc58b46ef9946322408680f30c821d7c31d86370c52100c1f885550596326c26d82750e860d74377847b191a12d45ee837f0b2e31d2377c10f0a72190c3b187610afe144c38b86dd1142327c45188890d861bba607d28f24d91fde01687f697fb34d466987430a8616545f74beb97d601740b34beb8eca1d8c202863707fe451c3374be3903a2f863a18bd1911621c43524b9b892611da5bcc4a717d12c5e8be85bc951308444b6c7770fc511b63b2875f17362ce2086c10d08da320c327864d0ebe190c320876108060fc41ff83f9240e467c38e85b501e62c5a236c64f08d921265bc86e917a11ffe19a81568eeb000412f913b0ed911b6086864d0c821d7c32187610e3e1c742bf846d06ba0e0c8cf8d3f1a5a1dd469885af1a6a150c288884910ea1fcc12f8bbd23551dd625a8a8888db34e40dac383233d043620183f108da06d4641810d0ca20b144b68774821b193c6b18d731ada1d0c6a7875f08060fc41628be10ffe0c7c5f18beb1aba150c0864beb8c86146c2358bea97c303cc29c802d0ffe0c7c0a586f5020e223c2538bda8fff190c1fc83f106121ffc1c341b58c9e06d2086c10d16a21bd434d888f17b747242134b738e2e476c2884b538dba0c720dac64d036925b60798641099a00c44b6847a836b100c1f882c5036a11b407984050c7618dc3148b53038e00b43dc800916e615545ed815096e716c492c4b5381e619043af863b0c6e18a46538c9b18fa328c26d8c8905561d0c23d85b1192a255e2aa854316a11ffe07981c7005a255c3dc47f7838e055a3bac0f30c82101431d86310c52100c266803108f611dc08085bb0aa2002421a80b30ffd06d632781b48a4f1fdc38b880b115506d620183f1058a2f841fc838708da1d7c3ba864d17d606d45a98d3919a6149c69f4b53894e19043b287610ebe2dcc5f6831f17fa2cbc3a1918316a52ff65b48bf58e861a9489b887096e7190c5b98cf4977f0844586c31f061106d61fc83f1070e190c3af84050c622c349438bbf1a72334c3a1836917c611ac5d685951a6a146c184814b036a21525dfcb0d094e03cc32182ab19da47346d2802d0012002c5df851b17e714e45f44bbf8c824612293c7430a4d1dd60798d47177e2fb418f8211005a1f8c004885d00161dd40004bed8c860c225f5c0f30c821d943b184050c76100c23b802d020200240598bc1978204b25f4c42717cb000440d88a30ed12f8e320917097c30fe41f883870ebe100c6538c9b059231d4327836918fa328c8e78743165d2f6e947805702592c764519238962f100c1f882c5162d255e0798009080a18dc1ff814f00ae059a236c46d12ae32343278b1c962f18ec3148b16979f1d843af8b4316822f26385870923752efe6d982ab1a8d255e3278956973b1d0c35246eb8ec61d7c3754b9b97aa1a645e7495788da255c58ec0f30c7618a420183f1058a193458bc4d317311bae58b86eb0dd21b9c58e46eb8ebe1d8c58b82830dd62d425ccc02d038e041a5c4c82f1703) (ReplayFast.packedGroup 6 0xe0c38f40b18ec219043b2868f0c860fe408783f1021a1f340fc8387060e02c437d81f7198907e60da86430c821d843af871f0e3a44bc53d86ea821f18a431d810d019e136c1f88403059603cc320840507f209c413a837f248e043c0fc833d08ee472c90c83411b6212fc6c443418ec6043406783f108060b2c1a080b10c8218a431d84db01e60cf423d81b50c861d943b0875f0cba0d14069894b129217ac37389410a261b0c67a43458ec60d043b287610ebe1d5447e8a9115162a3c54289ed09e60b8c2fc85eb0aca1eac3568c3710c90d0654680d3128d07e6087810d019e0fc420182cb0c5218ec26d81b50a0e1d8c3b08b3f168207e4361877283f3043c64f810d019e0fc420182cb0df1043e202810d019e03cc32083f108060b2c13a837f248e09c4314863b09b61d943b187610ebe0fe4087833d169a035406b8bbd08ee0abc1518c0b1b06472c90c84af122a2384488891712260e6c6d886e912020bec8ef834111fd043e08681f9021e34fa0fcc405021a033c079864107e2100c165827506fe491c1388c9f0c5218ec26d81b501621d8c3b0875f0eaa18c41fc865d03f216f423b91cb24320d1417d876d0f7e1b9c4b98513028e1e74068896311a625e4476894d12e2159419f86cd0fe11e763ce89b9152a2ad409a8cc28f7f2afc068897a8edb2af4068897683f303cc320810d019e0fc420182cb04e206d4058864307fe146c1a2814d001207e400e8252868b101408680cf01e619041f88403059609d41bf924704e202c432183ff060a286c013842b17d6053a141c7630ebe0d148b08282868b1b9c3768b7c8163193c32680b1036a043406780f30c8619043b0875f0c7618a426d83450d8a1bec2d9871c8df718a431d810d019e136c20183f105861f3419e86f91b3e36f45e78d6c8df318a431d810d019e136c3b18b3f036a190c3b087550f7e1be455b86fb16720bec0a386df12aa44d458c89cb0a2625bc09a8b36868b043405887cd0c5218ec06784db08060fc416186430ec21d7c1fc834514f60e1c184831f0e522d0c5a08b250df61c2c6de4729821a1f345a682110fba228c3f787291b1a12fc6d947298eda0fe41f883870e522da41b484bf19c11db66a784bf1ac51ca63e6840307e2033c16187650ebe2cac597869704be358a37dc7610ebe2d0c5a08b25156e1c2c6a38b011b190d1608680b10f9a06d432186410ec21d7c19e83450e3e1c7489786eb86ba15fc69491bb1a610d16086833d01621f34314863b019e136c3e78d63175e35b2058c64f01610c9e3b6800081630434067840307e20b2c32680b11a7e043437580b1019e1d943b187610ebe1d5431d862909b619bc6d88d89087a12fc5a18b3f16822b545d183bb068a0c9c40388170d86227437d46eb816234fc058810d021f0ac46d840b18c9a02c408680cf0ebe18ec314810f09b634e45a68b430e86327c6a346c58b6211ea087c1b50c8244bc08680b101e609d406786430eca1d8c3b0863b0c6218a41bf866f09b610f4087831f05f6084436f87e312aa21742de882108ee1b1429c9187084a34243248d868d8b06d432184090a2d043e314863b021a033c26d81b50c8244bc07986430ec61d843af86eb0e521efc19e84bf08f6363428987430dba043c5af8b490d8a361a3dfc6f916351ca637585390c5218ec08680cf09b606d4320912f01e6190c3b187610ebe302c6c18db3084a206c41088a310ba20bc3f18bd50422083423d83230642144c36e8dad0df212bc39486e9021e1b145a447298eca1d8c3b08b5716ba0b8439446f98ec61d7c5a186e9167d02c632686290c76043406784db01e6190413a82710ebe10142018c9f06fe491c37c8d39169a351c3ce874301a225ec09580b108551be6202810d019e03cc320827506fe491c0da8c9f0ec61d94337843d0c9a18a431d84db06ba09c432187610562302c6c18db3153614e4212881b11461efc4178bd508ee11ec8e5857f0a261b746d686f9029a002405f8c148df30a8c15782b10eca1d8c3b089510df22bc406a80d7095e245448887298e52477a578c7610ebe2bc45bf86c516ed2bc610586e915e12f5619e8d9b171a11a254dc10d019e06d464f86290c76136c07986430c8218c428d85170b7a102423b4a7b836a190c32087610ebe16bc38e488d90ea2232453c875114d254653d820b153603444a84a7b94f6034449540b1880a18ec20180b1025106d632681b4956f1d8c3af8b430dce2cfa0dac64f036925ce55b80d112e521264248bd497b3328c6d84bd781aa035c4864bd38c5218c42dd86370aaa1d943b1875f053e2d2c5cb86ef17b22f5c5ee86e70d3236c25a5c46d169636ca5cbcd8d18fa36f25a8cce51a7d2d3669684bf1a712556314863b021a033c26d80f30c821d843af847b067a2d0c5a08b3b226a1c246dd484b87f20fc48cf8386867b32ec4aa8d82836b043406786430c821d843af863b0c6e18a420183f10aaa212c6c48d3f1b4e2d3416184db1b6212fc236853b067a06d438f433d8ec204346b682a916821d8c59f875f16861d541fc83f11b7a1c2c3848b25238e2cec1c381830fde288445187dd22f61b0c19e87f0969b212c6c4810d019e03cc320863b0c6218a420183f1193e36f426d82cb04ea0dfc2dd874b11112d2e3b0875f0c6218a45ea8bd3174a1c2c2dd837f172d)) (q (ReplayFast.packedGroup 6 0x293e2f483af1439291625184189437003c3bb49d18216027a4dcc31f24c925de2348539094e10ea4b9c593086e10e4253853908d247ec445497180fe071c26b80ff057204b24b7c59323fa222a4b1c7970fe9255614f825a92a3129c21b494d821600341938795013d251e35e83350611251619a9264917f20f445f493b8046106244bc035112d24de35e8383060d244e0118206922301fc8a1490188ca22f621e847d082922c658e87689147113c015806c912f007c935488b8b261442441c03524d521d625b842690db1bd428887410afe1c92435c3a513a121a612a893a8fe31d643f847d38ebe1f4a432c1d9126d218e91e92308d8b021c36247e58eb21f921cac75b07292176059928690571d74944481786a2482a37ec75b0df906a60ec81a8834f07640d347478eae1d1a3a4c7570e911cb63ac872c8233077408c46a98eba1aa2357c75d0d5d058e0ed816282bf076c0af472f8eb21cba399c7590e651cae3ac872a8e631d643984801902e2002405c86910551f4643487d08ef3202c3bc47b390161eca3ccc80b0f311e4640587908f8b21743e2479790ba1e5a3c7c85d0f1d192e441864a9083220c42047fd91061ff2428c89710a1209e44b882690b722c442d4839916220e242cc8bd10b11f0e43a87c28f6321d43d8479591161e523c5c8a30f15192e436864a8c4321ac310486190ca188242fc8630c41204e43086209023217c31043e790260f9a3b3c81107cd00063b380008ef31de400047698ed200020e1c1d70385045e0ee8116838b075c0e248a189de2d8a44ec1e1159d222605d8b7491031804568484b8ebe2c8a424c761148920d60f28b6e90370794527481580424812407c023082d04560ee81148ff31d743fc4807806a495a3ffc1df24951fa600f91d6825b0794096412783ca049a092c1e5024904ae0f2812a8253079409441b383c206ca0d8c1e1036106de0f081b682cf078c0b347538ebe1d4a382c7630e09074e0ef81d28ea31d7c3a8474f8ebe1d3a3a6c75f0e991cfe3b0873e8f3f01ec3cf47dd83ca2bea3b9c3ab24311d2e044874a8eab02cc6a746fb84660f9c40786ef912e1fa2375c3e70c42487440a46ab87ce205c40a4637838e03fa2f5c0770236031a26ec1c724c1135e03f8b9888db11a4202d1fb0a210b362a1859123510b1e15882ad21090a0e26e862709ad052616383ed059904361588b42816719d435580b30cf20432087c43d084903de3618d3a816718ec31480b3021e022433d883501621c82059c63b0c6218a420183f1021e022433d80b309b60b2c37d40b3821e19ec044862901621d943b18631005a02cc00480f70b76212423c410f821e36346c18d890e8618a405887650ec61d8431d84d30ffe3224040802d0012199c205924e821f043c2f5867b0506043c2f5867b10961e7431b86290aaa18c42db863b09a602c420183f1059611b45a88b972362222415885431929043e040863b0c5217ac33d84d301621d8c3b286690cce043c15e802f020245dc59a410f819e18dc31485550c6217ac33d85b70c76134c32281490dd61f743778755103612d440340b3805a0224202863b0c6218a4201847708f616ec0e38009021e03fc0598772906b136c5cd482189e61884432888311021fe22f5c8210c5218ec41a84db050602245cd42838c5218ec26d86370aaa212c2f5879d1b7a0cd4141484b8c6218a42db86370aaa36c46338c9a904320d41f88403059618a431d84db0c62208404486fb88f61bec13a4821906a0fc420182cb0c5218ec26d86370aaa20846d98b970f3a11b2410c6310c5216dc41a83f108060b2c31d84db0c6e1554410888918ce1baa07bc08106fe09d41398b1701ed20d68be88349093102c3334835816220d4390c3350e4120d631886290b6e18ec2698081019e18dc2aa86eb10422e5c6d187dd24c60dfc5a580f704e5208631886290b6e18ec26986370aaa1d54377881b096a08541bf88069037367c2a18d92900f18ec31484d301622f4c8d846eb8c6218a42db86370aaa36cc5ec88a106fe1baa3ffcd8d1afa1d7c31886291af216dc19e859117b9186604086188fbb18ec31484d31b46498c31486310b7218dc2aa8da31b522e5c5e08cf88f9f1aec323428385061d8c3af88488d5702c435547ab80661ffa3d0c71723ee20d23cfc675052209ca3cec33d096a32323b9c05902591dc625f91a88eab18c431487070b6e18dc2aa8b511a6212d45d247298ee20002390c2bd005e08922f5c6370c52155438380b1080a18c42db8033066a08940ab8155057a491c042837f0bd6064a377c6310c521c1c2db875f174a228425a837f1b3e1bbc3a18bee8df70dfc2dd46f9857a00bc32382ff04491bae5ec8c9b179a1ba604086cd805a1ab60058008842b085441887610ebe25120dcc8310e41052604284050c62100c1fc83f106fe0c240ca81930292071c00482cb04da02ec0dc45eb981e002207bc63107f249840c980f7001202ec50e456582160372030c02700c10d1605891b08683165428741f990161e820dad1ef0421058642e879e821f02c40b0410d8ec21d7c35e8b5281e7165428840b18c9e19340da810d019e03cc320863b0c52136c08780b1067a2d3453d86c510962fb418f87288163043408786290c76033c26d81b501e6190405886c50df6190c32087610ebe) (q (ReplayFast.packedGroup 6 0x19d432348318cea0a4403d82708f9b08ac25d8ad48f3b016c09647918ed6204a2c6c7f90b1a04522adc07f031a02bc07e43ffa2b61fd21c2c47d0a3a24ea19ec47d1b7903de0de80f6842b02141c2827483730dfc13a40f781621d943b1863b0c52100c1ff877d09a6199c33480f71b36360c0dc8d39042a326c22e8253067a008c3238d830d7e36945ec84d7021e33b219ec1b90ec61d9405886690cce1df419e845d01ee319461a800d1b0634e410a8c9b0166089c31d862909a61914338855b161a18c23afc591080918c64b6820e8ab70fe41f884d7070d0cf607b877d1b0606e469c821519361d8c3b280b10cd218ec31484d322d21e7210ac0b3067a1f320dcc77d01ee366c0598d630ec61d9405886690cce18ec31484d30ec218c420183f907e2276c68b81b9067a326c017821518ca2cd414e827d02021a3c03f8671171a2da42de83871611085607b877d03720cf48b18c9a837303dc4ed8d170efa366c3b187650162199c31d862909a602cc3b0840307f206e414e84a500421a3420c9163006619c4241821483731d943b08695081249fc3248dac81ef1d9405887630cce10f43be863b0c52134c059876108060fe43af879101ee276c14e86950ab611f40dc8755896a479a0dcc7551a1209f462c40f78eca02c43b186670efa1e4422e875f0cd2089c21e863b0c52134c0598831107603dc0dc82ab0846309c629885d90460d16006877883731d943b0840307fe0fe41f89207189a30840068423103220743c4913b234a012c232846908fa025c2bf868d04ba19c40dc8d4681ef20ec3b280b10ec6199c21e8669044e1d7c3c8877d08ba20c4059863b0c52134c3b0840307fe0fe41f88b41167e0d149038bcf1a8e19c491d80f690771d9405887630cce10f433482270ebe1e443be845d106218ec31484d30ec2217441d8b41167e19c491d8c7490631d943b08bbd096a1d546968c2b18b2003410687e30fbe1e3c8ab913b0096096c12f8277012e1a3c23386711062498a3e6c7cd068920ee3aa885d179e36323c8c7630eca02c433486670f2211743cec7650ec2100c1ff883b04a51e463af87650c7618a43be84d30ec21294010868d083219c48b187910eaa32246c68cbb055a2f3a3c8c63b0c52134c05984b5042a00cc24142158c520fe41f89133070e08546b98869194d1d7e3b18765016219a41138667087a18ec314877d09a602cc20183f91af235548b08d0d0ebe0a743ce8bbd055a0aac6468d3122d200bc8b38c2f0212004402584230f22208a3cec3f901661df48b084030ebe0a7413b8d551af21d8c3b280b10cce10f431d862909a6317469891630f3a108c669ccd304b5458e017917698bb1d8c3b280b10cd2100c1ff8209068a094c8b4879c8ebf1df48b08d0d016635543b2863b0c52134c3b086950ab609f42528c5c8ab71d943af855aa2c302cc6aa87630eca02c433482270ec2276c1278d31185e0aac10687e30fbe44ec8a58695094a31748afc00d0eed2c4617d8206961f44ec12f4b058ce248ea2adcb0f0ab62c12587cbbd0eca1d7c58786991621453e339914780fa126c23b51398052088289bc67308ed0f760ee886110be49e43db811707ba058a89ac007000a04a409382f300e144ce2eb85bca25f022413a847701f636ca896c083001136f601184149b7700dc1124db782920b2401b82e7044536ce1e781d29b6315cc2b584329b531aec2d9851897cb2f942114da7887a19aa6d1c307060a0d7418f912c9b3f041c07f8d9d85d204b26c9c4b508c91e663cc88368ae3053c2b881669b1346f412e4d87833202846bec795064d35b606a81169acf16cc5e94ab584ee2ad26aec3a505ca101a630cc6118be101a674cce919ce101a6a7c47d131934fe8de825a86fb1af418b837c9a33193c68c4d3ba4361bf269ac31f041d043e4b7888b08fa211420a913d021d34a62a184249a3308f41104cf98a3a143a67ac31b0609339627f883499c3093c229866a99b311f420c4b5796ae20da662c43d082d330e2988518994746fc43c4c9f88ca455c44749518c9a11344a84b3988ba2ce264ac31f0609319e2a88807087213dc6334c7d803204a2633c43917a611442cf40cd819a00140644c158e461c7c1e6884a981f0d3c3824c0b896e24025fec10f082d2406480842297df113420a4bed8afe14e45e94beb86b21c12414c82910c116a621e84148b3f167c2d4863e97ab14c428b4bd38d76146a122c64f04892f363b4878b00910916122832f04452f0625a8465105e44f48934baf887a10425d2c469174747ec2874b9b8a3a2dba120c24104412e660c781e1035e18fa5cbc5230a192df68fd846896ef05843fa4b75803a01ba5b7d25d0a192d7e01b8b3696bb117420b4b57a37e096a5a9c01d089e105a5a8c449086d2d362268410969700d459b4b49855a096a59cc01d082d2cde32691a0883f12d420f4b2b80221dda202c40508cd1f463e883e6964715fc2344b1d8afe137258dc4a722a12c661548210962f19ac333835915f715bc3824af1887a147420b4ad186ba471a567c35d16192afe1ae8302957b004c3bb4ab78552096a45fc8bf0e912ad61138202953712dc8a78464952b105420c843d0a3a2a3e2128a8da34e1432545c779106e1192542c00f0ef10df61b8830686eb0dd41be4a7b89fe04aa1bec37d080d) (ReplayFast.packedGroup 6 0x2cb2555c1df03c21c24521ca4315554b862268972972f150c5cb51e5896a105c20c843d08fa479420f52dfa49e18fa96ec5dd248134362ee8d0c86df0dbc18352db86da0c1a4f9c1d903ba075c470806513e54b663e08174a5af07640ee809aa5ab0d4c969c57702cd4b4615e8220a59f0ab435152cd82fa17740db519f8cf6467a060c0c1239d04b6177812ca59714cc29a863ea59310e427b843aa58f0eb4172829ca58b11e427a847aa58719c435a87350e454b0600e8412a57f0fd41f68189070d21a62278868a57b12ec636489f800a227a8f3c37f0c7513f62ec880f09fa479a362c6c50b62191428d52bb857e0adc2034a458042291295cc645256f1b741aa86e2a56b0c1c1a48308a567125423a40e7852220c43cf84a50042276c07380caa3a719d48e951658782081c8b2820497b312d45ec91269a8f13d435d8c8d0d762f4c6a38518a56314a420b513f803244fa8edc50f23b61c52957cced0c0211e2956c64d089a19aa955c1e503be10041f7810301fe00bc16252a98a720542953c14f02a600d42aa529d805a03fa6bdd29d1af54a960f281df254700c426680fea54332442d88c72a53f10f4036529d8b6233724f2c3fd07ee10041f78c610b6231123e3c1df03c627920d3c1a7038649d43e3529b8d720c1294cc0d118f14a5e0f281e3044e00fc0398c0ca52b1e2c3b45293869a088a8fbc4fb23ed4a461a8834904454a3e32283a507521a4a61ac01f0532081a082c5d70bfe30d2081c103000e0412946c36f080d4a2603f81c709ba4a1e0c692858bba2872940c453005610da369c6690cd615e41aa86d30e0949fe03580710a0620d293ec4b717d149ee1a48204a4df4a4408b526d8ada1552935c0d1077a071242fc4ed0b96217a931c02702ad496635f92590612495e1e281d30a9e495a92cc6bf0796052c0e992578c0a146a133c49504cd49463228641044a088c182830907860b9c1a88319080d493e2b9856b0871492e311862f09b10a5e2ee85ba85270a5c1498406a4930f343048752a48f0ea4424523f8106133423b523d8ed61f9a19bc033066e089291cc503025548ce27d92318c02136a11dc01f09360a6406340b38476006c014864f1a320814059922384460f241a480b0a43b207421143d387a618440e941fb800607ec110521b84e2001410151fd851647f290cc28d0d21482e00d824f240b0a3410151fd84e209cc64d81bca3ef0ba40778128a3df19ec1e483c10c51479e2ff863f0ada15ac40751df8046106423c8dbd0ae618042eb84f70c7d474633d919f0e9610dc21d91738bfe45ca8dac60b1b6506f600f828b037a46d48e88206974b16445d251dd810a09ca8e9c007000609cc1388203040e47041ce91d2a3a30e748e851d78cf618ec13891d3878647461738406a39f179c50e51cb8bc628728e0c20706a2080a125c01b049608128dac28b003e06f41a882069abb00dc6ae51b18bbe18fa8d7c23d0c9e080c0018222a35b00dc21d51a18cea0a241fa83e904de09cc0028081040608f4165519f811211da8ccc5910a21465e27a84d8a3170d5c0a751878052090c10e4dbb8ca236ea236c59108d946162d78bd2a30709d41cf8270a2fb091c89c51798a0a0bdc4188128a2e715b45655171897611a2439c88d10e5459e32880370442459c13a40c985221e7c06483a1030649028b5c491089618fa8b4c0890cf6194401b86290442459e13883c122cb0d2c89b463b8cf618ea8b0c109020144de176839f080d36b62cb87168f67143c3d9884c9b1b07940f180291b19369666881991959363600d8d8c96af077c0f18b569b37077c0f0837f0319363611d806a9af307940ef8d789b070e042dd4d79857a03f26b9c227087a01ca6b1c6bf0a2d179634786910752179439f4d5d8ca210da6aac02724d5351e2b58d398c0e18fa698c5af08f134b635e83069a2f1af41824d0d875649024b8c12d024e0ba44b84d09810619dc23c4ced892644da50bc57d06b6059a499ca17012a02644994a17942e025c4754cbb80322872653c4a504cd326e03d8271078609ca646c5d90bbe1462644c0cb018a0bbc09540b181623572633c0b118cd2e660588b988b3f02c42cf437581620dd2565c0b115951eee05887ba90d702c44354c758162488a40bc0b1102d3196058923e8c7f02c431f44078162101a62ec28704e1316637686a4977b15fc253847a965f0aac5974b2d977a2b22521c16d14852ca65968b2f0e122ca2629c4950f913136266847a950717f41df86ea950327ac541816f150130d628985b8985f034c0688b349857046c0364c278046080a610c36904bd2f662cb91ac979f10f4211463780fe18da10ac67904292ef65d5816b14cd2e36042819496d3165c1b491ba96af0cd40a749db80f6031a2f5c0190bd525c604082708efb164c2874765806e088a3b1c02524a91d8601480088c7702241394629811209d2201c43d07f312dc8f343f1806e10e20dec28b003e080a059c01b016503de00e8414816708ec10140b181ee1d943b0840307f20fc40de80b301621a3c34684a5053a276c16240b18ec602c432287650cd203dc20181bd01660fc416282130efa18ec31484d3059219c4333845d005e02cc31d83f907e245dc4b8838706112cfe2538b00966b2d5c23245278a4e097a586c2b1041921a601584389077))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc54b86d716262b2439948038d8207540f0872d0d56299c19f86658dae28b2188c1df03c206a4961868110aa27f41d992e50d8207541b092e30daa1b5c52d8a2d067e04d49178803062106860cf8699258606821a1c1df03c2298c0b58ac48343077c0f081a90c560fbc3a8885525ca07940f186610cbe01cc0d08a57007e01144b341a183be0784506816b14ed067e34c92c30352077c0f0868110aa067c5948ba6833f077c55281e103521a64961868110aa17f43ab92e903ca256c0f189d3147a075417184f30ff2221444384eb033e2b8c3328b910082159c08c81a11079067e01f83430232067c3554b2983ca256c0f189d30cc2197c5718ac780e600fc52bcc3b18721d0c619469987ee18cc34c873f14ae2b1c58986c31652255e0d4895717512ca61fe86390e092c4e0d481df03c22cb2563ca5707ee18cc34c873f035218e41fe81df03c22b1c0b7817114061b0c3828a00958f295c1fb86330d321cfc0d4863907fa290c36187051481295e34c8a5695731d4442a4a579b7206a431581df03c20fbc3a88dab10aa1d0c6da4a538a8628a62c9925e93c312d4621498f851a09ba4bdd17512bf1eb4000495783be0784563494f89b611ca424c1df03c6000c0a846fb80fa11e20d4c1a90d3319c431583ef0d7a1d4c39241a983be07840c881a90df633420d4c1df03c2064467b8cf30c560fbc3a881a919ae19d40f2863d0c3231cc34c829f0c5233ac26c874310921efa34cc1df03c206440d48cd70cea18640ef81e1032231cc31583ef0ea233cc0d48cd70f3e311467b81e50c7a33ac3a18849173a21dc8ab869919c61364232897b012a295a424c4a709761d2c67146fb83be07840c881a919ae079437d8c7301022124253929c9093077c0f081910352335c33a808104e60a346668cf719e633ac13a829f1092489c6714849973a21dc8ab83fd07ee10041f784690b2219246748cef0f971adc66146fb841218ac1f7875103be07840c88cf70d321bec6798ce3019e18ac31e840107de33ac16584d90e8612ec5a146fb856233aa34cc1df03c206440d48cd709cf19d40449226838307940ef8ab912ea034459d41a98df6077c0f0819119ee18ac1fb863307de1d4442481a90e7e1f2c0ef81e1032233ac679874303822ca43868b608383077c0f0819119d633cc3a1825507fa07941fb840107de070415682ab18e6334408192f3005e1a64671822501fa08842c8831f00ee33a462286bf0a360c1c29c920f0dea139c64f47cb83be07840c88cef19d618e41fe8cf30e0a1d0c5fc86c317f51bee0ef81e1032233dc1fb86330d0221240d4873f0f964a2c1af836503be07840c88cef04aa18e41fe87050df61c343618bf88df7077c0f0819119e618e431583fd03ca0fdc20083ef03c62fec4f38c01068e1bec35f8ce90b22338c1648083254628a466e46fb88020fbc16281e313ce30140ea82090612084c57e803f05be1bea45bc40107de0b123e5c1df03c2064434081a907ee18cc39f92eb176633bc31c83fd0e0a1b0c5d846818c560fbc3a841a98d72255c0ef81e1032233dc0d4868103be07840c887cb19d60ab45978b548f9707940ef81e1032231cc081869912be2d5234ccceb0c5618f415592f314a63342340c2550d0206a2341c40107de0b22340c40107de2f120d4c9571092077c0f0819103521a64323867d0cfe253c58441a992ae21240ef81e1032233dc12a835f12be1b040ef81e1032230141fb840103c6278453486470d022fec2ea88650e6604c445b8b6b0f960c6c0d4808d01260a74589468183be07840c881e50d021a0c5e180cd09ce31124afc1df03c20644945469983be07840c88bad174e191c3398ce319d61a6434b91ba92af077c0f08191131e255c4af92eb83be07840c88cf7251733ac597c74319e5257e668825508020fbc67582c5165d255e0ef81e10322263c6688cf70d72095431c862b07fa0fdc20083ef0e1e257c674859119c619cc3238ceb058a0aac3268cf312ae33724afc1df03c2064467b870d0e1e263c35c83f712be334412a840107de33ac16282ab16c1263e0ef81e1032233dc35c8cc307fa0fdc20083ef19d2164467189898ce6480a4c3c7430de925f6339895d80fa126c23c494f84ee07940f080cd188a025c0498a389093077c0f0819119ee07941fb86331092257439f86b907ee077c0f0819119ee0794424895d04aa0ff420083ef12be33a42c88ce30ce6191c3278ceb19e6334416282ab0e86252a424c1df03c2064467b81e507ee078c47888d912b626243858987129e2124975897c929f078c0f288d903c223c40ef81912516253a4afc307109214624aec95d0e1a1c244af495d92ba1c3c4c752f5863614da979c08303ca077c14f80fd005e33ac1558cd0a5e3093c10152ef8a862a365468426a5db12ec1568b3483830a7c0f281df094e0702975c1331951070608181c0a51704c465443e7806203f20e0c0d518e506fe3b5873082bf226c37e4115822a13cc17186eb07ce0674945815e822b0b8c0e081bf07ce13ac9458114a5d3077c55281e1077e215431583ef0ea52aa636086fc9483077c0f08aa902da2902521c1df03c2290a973c1df03c2078c4cd816d1369045608a819902bd2b1e532816b158d2b260b585d515914b960ef81e103c626ec0b589a4a5c7077c0f0870f0e16) (ReplayFast.packedGroup 6 0x2836019832f2316088a503c0290445280e78b8f1b096a3c52500c2e902550e7e1cf80cc8537135430086070c510a5614d8295080d27f62c9846693eb0cd418249f186d244924f7c35d0719274e1558f4493a30e043cf498f806a11442a5843892e3175c2ef847892cf109c5de851092bb0e041c6495b853e08324abc019085517062d785c11a8e11ea474c57f0c51226e2c9916e91330dfc1834893806a10e2444c22b1bbd126624c863e90cb45cc23d485f8c4a16ea42ad25d0a1d213e1558da290731d5c541431186960c42410c75d104106860ee81a090070f0494646d38c861b4a2adc0030ab51ff63268c668fcb01e45cc47c78112475a064c07b019106f61e181bc8f4f11248b54767a2ce36ea3add1df08ed1cb633d912e868f13d41a342d78d6e2f520d1c2d703451c3e1a5927a8dfb124c95746d7801a2742073c07f01cd1b5600c8d548d3304b44b8468ba2d236ea342c01918551a063ac88648ccb19d44c74661805e4b42314c6bf0a3517be22c92b08ba30a348e945c780fa4aca11dc07d0475170633b8d308b7f02046bc458f86fe2e320dcc085037116163268ce08ad317543f243618cf60d82060c3ab018113ce01a87c689db020c95244878ca246b21f8c64d25010ed632883f08167363405943b3810a366a1c9c67b0c5109160198244871b1afc183438b8bc622221c4c4fb02510d860448478868f13dc20a4343897e0ac4580433f86da4aea188c6430c820f2417382c50596101c040836d060e205c13942dd8b82188c2df42db8d4a21c43ef41ab8bb61cfa0d4c01f2489068e34d8aac833f0b9c1e48213058504d610481df03c210041f780cf05620b2c4f641158baa1cca088c1a903ca077c0ea81e103c61a6436092c3022204d44ab875b033e0b7455289d312b61a042b488550bfa04541cb83930346066c1cd8b0916ca2eac36d868b173e2e4c0d5885e822b04d40ef82dd154a07840d4869925861a0442a83bf0222255c0f189d3068e15a40f2895b0eb61b040ea811516120b6c5c34115826a0b740ea81a903be2a940f2895b033e078c4e9811112ae1d6c1a381e10d324b0c3408855077e15a408a8ba70bfa1b04343868916262e4c2ea873309da1e4216ec19f022204d44ab86990d8206a49728569068e0b743f88b1285bb06a409a81d50222255c0cf838d25ca0d1c0f281df02d6243c0f0869925861a0442a83b505ba0d0c3ad86850d0e2acc54080cd012a0b6c635876706d21ff414042dd8eb6068617184f30f4d067e088813512ae1d6c34c92c30d8206a40f281df03aa07840f18a3d11e226944fe8569068e1a0442a85fd033e0e2c1c783891432299c516868b0db6293452d8d3b10bd067e0d081df03c204d44fe81a90d324b0c34088550bfa28f41d9811112ae078c4d283470ad20794478875b0d82075416e82db05c6067c50c834316261a243968a4d0ed613b42e8881285bb1d6c0ea8b868343077c0f081a90d324b0c09a868110aa28f44fe83b30222255c0f189a5068e15a43ad86c103aa0d849718b87033f07840f288f1147a06a416d82e314321a1c1a141358d324b0c0d4862b03be07841f78135033e1c3c55c419f835204d40b781df03c607840b88991022228041a385690eb60794470869925861b0431581d507de067c4fa84ed0b8a1bf444d883d0bde2ae20cfc1df03c607844c88a01068e15a436086fd03c207940ef88e1112622643b58c3705ba280c34287f913fd04d608886990d8206a40f281e125ce29042b48347026a23a40cf81a114721bf444988990ed630dc3fc8a3f0d0a290c16ec5c70e5506860ef81e113e217c40f288e925ce0d1c2b4875b03aa13b42e29148833f077c0f0813513e217c40f288e903524b9c0888a41068e15a43ad86990d8207542c2819f147213b48a4419f835216140ef81e1026a27c42f881e511d24b9c0888a410ad21d6c34c86c103aa067c449889b0ed620f42798a3f0d0a1a245218a150e65067e0d492e7022229041a3856915521a6209ac1a925ce044452083470ad21d6c0f281df03aa05b42e48903026a290c0cf85970b1e068454f868510422a9a0d0c4ed012a204c41c8486833f077c0f289030d324b0c36081a903c21bf444c8c370ff22a9c3428687019a2a7c540809718d504d60d492e7022229041a385690d321b043f841118d324b0c0d481df03c2067c0d092e7026a05b4340885502222aac16e8aa10266332216ec1df0db22a4c0988cc88223077c0f081a92586068409a816d0d0221542f7875703ca240c2e492e70d82075436a86d715422a4c2b18133067e044209ac1a903424b9c96186c103ca077c0ea81e111d227c434085f110aa1d5c18886d50dae28ec51585c30ac60cfc09a81119992165c2ca8cbd0a4a19cc4ae8857109e310416e88130222058a188c1e103ca23a497381e314862aac2e3872b116a30dc3fc8a3f0cc2197c5638a0683434b0c36081a903ca077c0f081e302de05c447089910d02215438781a114060e3c39688b5186e1fe44ff86610cbe2b1c4f441a183be078c0f089910daa1b5c4fc89ef026a33220cfc699258606a431581e503be07841f7819f25ca06841a1875d0ea221541da896711e20b8c3fc8311110e21f43b58803071e0e243328a6692cf1d740d492e50d8207940ef81d502d60e3448782e30ff2221c43e86ab0ed6)) (q (ReplayFast.packedGroup 6 0x33fa9aac04f00114d1e0a58990830b0e3435f836f0daa06149a3818b143a4a149a9c5e326754c3e297930ea68f071c0a593470c51062e0ed81d903ba075c4c8805711c1061601381db03b2075c215817f030a062c4c881470c514d46009876889330d2424c534f855608323d9c5230f6645d2515c34914f628ac8f1534d8e6a19c4961871f0c06175c2dc534b8d720c1a9a4c9f5066a190c1115165a63e45941c65347831249629a2cf191eb6165c7b553438cf21c9290bd2171fea3fb42c88feaa42f485c2cb859520d11be683e8fef0b2e41aa30cc67b0df2186296fd2df09b54d0633d808906ee0aec13a533f8066053a99ec0230409338667090ad1ffa165c84e4ce199c216542c88ffa99c33384802533b8d7e146250ac97114294ce62ec846b0b794cde044867b04e14cd62ec85bca6670c6c1005331a4c64b540a95323a6460b72992c0190ec128361958033141a4c9457041fb856a07ea997c82f265b21bc5ce4aab810a2aac0c6532b9fe61d0c7f7485f8bae217c29b5329894e33b2993d2350b754c961968353029d4c8e2dd85d9233d4c861c68d2d05b90a261e58308846f0a2418b82730c8a0c1a0fdc23703f54c7e35f8304a63b19d413a48c1805e08723c3c7871181486e2f1924083f70a1490d864103f54c6e019833504394c661bf808504d94c5e17b8128a62b0ddc1c08750a4370a1415a921aa627459418353118d6e145c0019172a61f1adc28c42eb87920bac203467f8cfe46ba986c0c509f603a4644530b806a152c0b3814ea6131a4434683ad0bc21cfa983c6430c8211e428c851b0bbe28562b58a14a60b175c2b585ff0c7d45ce8b984168e23164438846df86920d3c36f5173883245cc28c53038c0e13628d8c417082a15ac8d85301892a105297fc2a9055a429a2b2c2b10ac94bf68f5856481f303e40ca4c678c9a319a05ec0bd239d0c4604380891fcd086e10d83109043077441041a18eba06823fec0350ff90a2e03d828a90cb020c43244518c9a11422e0c6770b8113f627e893a94f719e453d41a389ca068a37ec6730df9228e00e88a296c3021c5b04a9f810e2a7a921c0852485263e326898ea5f719344344b5780662d5a97cc03122594bde06f857f06ba06ec0ca52f38afe0652975c2ab1ed91c7639a871ca5d308f40d441fb840207ec10152e7894e11ca594c673165116fe01b82bd0b7e020433a8766940f193c1238a06a3fb01ec8fe52e58cea1862971c24f003608128b4c08104e5319e04184cd0062319a597c031165d2ca60418b289b4f45a46d352158e6a4852968c6790e6a0a44349428b8cf20a2a959c7350d1d469e8d384249b4f44f489484231b4e08328a4c6b522912d8633b8b60953f19dc54f52b183b2076c09d52af8e860aac3524a378cea19cc82846a98cea19cc85d44ef89de111451b86a8a3a7089c3354bad8cf60a448e948018c9e2eb2399c54316dd0ace39982b3100222e2952c6b920c54a8e2c98fcea51b1654876528b8a8603ca940c7e3161949ee39a868ca48b1d0c38852438cea0a3c1b98272a45f164c23452278ef22d92095c2f30255488e304874ca41b1ae432351df855616541b491d78e86149a6d3c2271b4d474e24d8692a35b0aa47b2518ba4ba0d025d1c47d174545ae3bb8876a2d31a9c351516784ee1a428a8c96d22f52ea639a8ba92585452639a86e2a25f25b458c4ddf8cc61a526dcc5b9022136d611e82029b5714e45b74da38c92446a5d1c593174627f26cdc2ad04bd25de3bc925f106e25da6c6c10904ee490a6bcc53924bd35568b68b029a8f164c6364d3990f21a92698c591257934668c4834099c3164c8524cc38bca081a64fc31f02a5114622886ff0ccd319e21b8865087522fe3ab88be98570ab46104c05855a1dd25fdc2ab0eee1f8c3fa8bfa90cb13b42668865247d06be0d78c8898030aac5fdc25b156a08325fcc67904e92f561b48b98978b165c2334bc38cee46725dec6bd24192ece29c8986976313341f84bad9a3208f4102922304052eae94880b097531c745d3c3c70ea50a2e8fe828b1475123e33b848e8f9f19dc3e74b9f875606c25ccd1bd22492e4e15880de97230e840d84b8d92da2c325c3c4d1099218fa5b5c4bb21dd255613b895496cb164c426883712ee222a5b0c5b508f12a5e3f18210947f1ddc54b448f947e16b42d1848e96ab0ab469f41f983f221e251fc47b147e11e259dc3c905852ca62768b28965f133427691d0965b11ec23b846b1aba45cc2434b29a47e13346ae8865090d2c4e291850e8f331e642334b09896e31b2571c4b722a117ae23e85ea959307640ed8138958f20dc6c94ac58bce06ca55cc30f12f52ace0d883a115570eac1394aa980d6206c0384aa784662a963f68886954346cc06d46858ae615dc3424a9f8b6a11ea54bc7f5156d2a4e3a086a49507208c42689669503089c0354a7b870209ca53bc59310a9299e311862f09a5298e1558d3e94b7150c2134a578186031c2f39240949b18048994a438a72121a247c07d091e18fc2628476948311ec23b85ff0bb216ea51fc4cb091d28f60618a7b01951f7634a87dd018d28ee0f081e5018528e623b86010b7520e60eb8838945b0c741c0834924e128ae1e480b089330f04203448f891e126250cc3c1078636ea38cc3a124810e8e38c83a30e7d285623d92c51a71) (q (ReplayFast.packedGroup 6 0x6cc1fa862f025101a6054805504aa07740eb88fb00d206c41f483f50742240c12b82c911f901a60ee81d700d2241c05585e7003202a447d805504aa295c38c83e907ea240c12b88fd0ec20b0a034c01903ba075c05488fb01d6061448182fb11fe051c38c890d0bc617744858515121e01a428488f903fe07a4687406988fa01a42094185815203ac02a81d703ba095447d825711fa0f241a6818507ea0cbe19a82c2830b11f40ea82eb04fe4902054c3ab03620064054842a81d7076c0ee81d7118a06141d580b501d618bc0db418583ba075c0ed88c500aa09544d78185136a095c4d883c905030ba4164418583ae076c4d781dd118a015412a83c107420bec4d981b1015e028c09080090ec2014416189ad03fe26c40bec1e918ee0aa467d40eb816a20d2030c25713610156030805501d6021403d808102fa06140eb81db03ba23143de8007000a0a0489a862f09fe06dc1d583af0d290a060eb81db03ba23143de8067103649fc1fa81b70bce09fe2f48694830b05f403080eb010201ec04283cb03a6188c0d9417d80c203ac040807b010a022402a81db03b207740eb899111860f2c1e981d30f7a26ac313860f134e44d44d08697192e365425b844f1afd057e0be85dd113a002209ec06b0696210a075c055027a0f2c030815f0f3e19d413a8273051e0b940ea840706960d3c0c280eb04c3009c00e806a81d703ac41a862f1439061617281db03b2077446180eb103608520afc0610cea04f402a81db03b207740c2829104c2057c461426182f62aca0afc13d079601840c2828703aa0a3c203834f09320a3402a81db03b226644d4826102960a0401280ed001207640ed89a11346187c30e83df0072016c4ce8435083a32dc2228d03061e202c0af426186fe018210ac7bd0cdd06160308675027a0f2c02a83e307be0f6c0ed81d903aa00e41388185042a03ac13089950502490c24c840713320d2c13f899285030f2c0e980270c4e31f4004426181d60f2c632832f0595085602a83e307be0f6c0ed81d903aa077401c88c311920e8463284990696233413f88c6830b076c0ec81dd05d20adc461817b03a6188c38c413d80aa01840ed81dd03ae231409e8675030a0a040ed805503b2075c4c883a100c207546328499069e0d2c4d989ad08b626bc13081db03ae26fc4d9861d0c360f7c1ca81db03b2075c4c8861f0c3a0f8c1ef85e90d0e06dc4de82150d5e1cfc43f86c11a75116e1f183df07b600e413fc1e904fe1fec37782348503076c02a81d903ae26441d081dd118a01841f183df07b6075418f8039011a046c09080b51062319424c89af053e0d2c4d98c35050226b43fd81e90dde31dc118821123da036209ec1dd00aa075c0ed88c503aa01840ec899104d619d43cf8273027a0d3c1a481d703b626cc4df81d91322187430d83df08b60e564e087af072a34ec459445b875617a450e424b8692092a135c3c907824c7202ac05500c1098e2c98174830b0bbc1748270827b09d413982e90756101a02ac141028e07640eb803900aa1474013813d05aa116c0318065030a27ec4f981450012021403d826304d62b2c1ae92fb09dd1ef6282931689df075c0ec84ef083a0a0c4fb44ef83b2075c65b8cdb18aa05cc00987bd0f5a4ac2135c64104d645e4335426380f607640eb89fb0c3a098c177883513da0e2428289f713fe107434d84ee959707640eb89fb0c3a09bc17491f7025210d44fb8505083a27fc6428d75097613ba22dc1d903ba075c47081858012178c042807b036504f60c585e31976490c44e4055803a015205bc1470366177428a4055882e106421e805513e6179c00480ab010a06ca030c1dd03ae06146ab8027027a147403081470282007420b8419087a01944f9890d0bce002428480ab121e06040d94061830a355c09e851d03b607640ea801d082e106422b845b25c60f2c0a58061134614244d286051595018601381d50bce18fc0e481b3016e018403552e383b607640ee81d7132223142f380b70182019c27e8203135e26b44d981e919fd2e5e35c92e2827b007409e81d50d722e5c67f92e386364c4a5cbccb1002e2d764af92b080c3009c0ed81dd03ae01b446280610daa44fc03e8cd503a63544302859311b1210e1d5840705da4d1a09ec1851aae3594421801b196233fc291830f027a35a2421c8430a3a2d72421cd65030a355c6b492e3061632c409ec1db03b204f43d688430a1a2e5c29c9352a5c74b8c9ad8cfea5b34b64423535b8c9235929acc5e30a6d4d5e17782f303fd4d4e97d8d48a68f0bbc0355211875602a40d847af83b6075c90889b289fb0e9c50e4185830a1afc0ed81d903ae4d4c27e85172676051c2d09359268d13f66588185061613f49a986d5189e004c3d7879503b207540ee93570b5616842d992470136027413b847d003a14a434a84150a0218fa9acc3a70daa28729abd353030a0bec31486d5029606448e5c3a723954d4e6588185061613f43d787c103b607640eb8cd502ea15fc314933b0296051c4c883a7243513f635f81db03b20754564813d002e147467f851709fa4cea0c2c1d903ae0e341ae818519aa05cc3de87ad26ae1c642ee9352a6af32c40c286bf26ae052c92c8517227e1474627801325614d5e65886bf03b607640ee81d7132223840a380630a2e14749588017267a) (ReplayFast.packedGroup 6 0x1440ee88e100c604844f9805504aa00e402f8209167627b415482ab192d018603e800880bf07640eb89e90c3e18741f183df04661fac405844680b7051c4fd40598282014602a804f00a207640ed81d71322052c4d180590796077446180270012016c4ca82ef014a04a41c4881b0c4e13fc4d08435133a074c4cf841d010e061c6ba84611349016e01381db03b2013c0eb899100aa01440a589a300b200240ee88c300b6019c281899300be1ef409489a705d2265c12b899b0ffe184430782fb135626844cc93570d2e07a4688405f83b2076c0ee804f1186009c0eb899100aa01440a589a300b200241e5825502421b54053807d07a6074c4cf89ab0c0a183c4d289a108c2017c197899680bf1a746ca405b804e076c0ec804f03ae264402a80510296268c02c800903ba230c12a899d00e20bcc0cf899704ae266c3ff86270c0a183c09489a5134210d4053807d083a267c2308d7480b307640ed81dd1186095430f861d07c60f7c01c801900b2016c3de8993133a269c030899500be228413e8887187a1fb41198209055205244cb40618f7a269c17783891342228420e888510161112028c1d903b6013c0ee88c303ae264402a8025023603b407089a1029600244d1800b0036016c4ce8435083a3154681827d1afa4b5a027c051009e0f2c0ea806906920e9c2038061023e02ac0bc842b009e0f2c03483a703aa0d24203806105ee0bbc0288cbb239e09fa055c1d30c4606da030c0eb00c2013c1d381db03ba015417d83cb03aa0d2420380ab05ce02d6013806a815702d405540eb80c2013c02883a7259a076c0ee88d90692186c1ed83d9003632ec17d831d036217a446786c102d22374386836b0e5d01a6030804f00aa186c1f183df07b6076c0ee803900d2009c075820902fa0e841d7817b02fe04f446688c9119e02ac46388dd01e207a40af823111b21f9c38681be827b04f40bd417f82f605f41d080eb004e01a4030804f00aa076c0ee82130156038402c800882f705f41d783a107ea01a40758209004e0184028804f0796015412a81db03ba05ec0cf80ab02520164313800902f2074a0bdc04f00c2014430d83e307be0f6c0ed81dd00722aa4002815f09de233446488cf11b2231c46e81e90e1a116a075c051009e05fc0bd817f004e01a4030804f00aa076c0ee83a1027a02ac07880ea827b009c09e804e82ff01a4030805100aa09540ed81dd02fa0fd41d083af167613bc055417d809e009c02881b102f203aa0bdc1c7036104f607080ea8157232c4648257119d01a60308051009e0f2c02a825503aa0eac03480ab016b009c42140ab83aa015412a804f0796014403083ab00d24b340ed81dd080e0bbc46c861b07b60e2c65d81b111aa17a40b4817b11ba233c3868731029622b446b88590825028e320868c80d30fec125829c80cb00a407540618282013a028c04f0282009c00c805100ee0022028c0510146255a028c0270032013c1e5805504aa076c0ea81dd027a01ac464834b033e232c12b88cf02f631940e9800905ea181430780ab00fa236c46c88d311a21a6c2308d94809f015412a81db03aa07740eb8069009e23140308019035a02d408d8121135e01940148b3b1362095c4da849900a2075c0ed89b3135e26b40ff817c80cb0e54030c1d703b6013c0328061135e0eac50e91cf0bc624ea030c065003607740eb81db009e2314034805504aa0614028817f136a0604030418584ee019400d820280cb07740eb81db009e2314034805504aa01940c289af003a179c1d083af074e26d44d98257136206044d68599136e014c175418180a2067c0c092608b33089c0f485988bcf007450e91cf0bc610622ccc1d703b626b40ee88c5007210f402f8071137a00943de418587560a72032c1dd03ae076c02788c500aa0bbc17482f305ee26bc4d889ad137a095c4da801d00d207740eb81db009e231401c817f00a626dc17d805f03d226ca02fc3e307be22845528234809f0614527805f00ae013c0c2806900ca178c50e83f50756002403f84ef82521ef427f869480cb017c0328057082d0dae456880906d50bae1d0836f0c8a1a3c0c092610f79017e0c2834d00d201540ee81d70072009c02f88fd05d60fd41d583a1075e0e9c4818915003a075c0ee88ff11f60f2412a861b07c60f7c1ed81811222243c0cf82c30e1a23e410481e908b708c491e87308303060400444138c36185c38685090b310bae1e481d5143a473c17584070bd20b9434a405f804e0614034805503ba075c22d84ef120a017c20944ef943a178c8e7843d2581116e1d583a111f6095c481441383ae07740a3890d02d2186c1ed861702fe240c12b800911f606041d5890f143a178c2f4890b122a1424386859910b222b439843c18aee105a1cac069016f01e405b41858daa01a205bc019001101a605b806901eb0094075c01d001102de034805503b607740eb807701d602dc46280e31362095c5c889b4816f01a403b8005016e019456281b30bc6104a05bc06900ee07740eb80b7158a241a05bc1d703ba01a4075805500ee06c41d0890304ae23f407a89090106051c0d9890d0bc6177448580b7121e14242308d8e81d701a403b81dd03ae03ac5cf88fa81d74844034807703b6075c4d78065158a02a6002841480d303ac03480570152028c9aa40a98362)))) (q (q (ReplayFast.packedGroup 6 0x150c4454413845608321ffc01107cf08ac31843e3982212fc61941359a56360431581e503c218f420083ef190e136c16582b1026a23940698a2087bf15fc92f43db889a203a1ecc1e503c2042c0cc88e680db07940f1806b00da089c21e87a287a707940f1801d08ba01b212cc02702a10266002862b03be07843198111031a16e204bc1e503be096404b83c7013223ec06b8930878f07940ef81e111ca035c470409783be078404b80d3012a27aa12cc3af012a09621d7c1e503c224d404c88ec84cb1af413243ab80fe063a097cb57025d0e2e25d82ad173909963279208843f08f4327821e83ef089c0fb8c95041d07f623e8bc6837f0e0c2d98110825f04bc0df8277000e07f40ef81e302a20e2c29c8d2f1a4e34dc695887504ca334a144c3951aee0a246c04395896e12fc6cb438b83be078c0a78151063e14e41c48d610686352a1c4cab706d744ac58c41fd83ca077c315863d09a610041f782c5020631ec64c81fd19010cbe14f8b3e85ef077c0f1913d2252109c1088539193d02d615481e503be078c89e91291632083418f822702a602d429c8c2d084a011402188ca816b07940f1801b016909660ef81e1144203444fb41b7887a2f920cfc02700d904be0df81b70c560ff40f281e107ee18f420083ef03c6134c16292ab053204bc6a98d61240e352c6408c5105120ac4510893d02160254612825907f2006c94f412f836e0a64315863d037e134c955840107de0b1413b81e503c204bc0cf82f71b0234dc64c8c63096e0aa419742f7833e10041f782c503ca078414482f718f630fc155832f9442025449e42f788020fbc16281e503c2078c132825b1442272c49e87ef012a44f48948c4b18ae08345e79296825f18ac31e84d3025e365a0cfc19f190e4bb46c0425988020fbc162862b0c7a134c1fe81e507ee078c6a98d61240e352c640828905620fe401389cb127a0104612412f83c2078c6bb8d2f191612fc1588a3f1442272c0978cbc837f06fc0e0862b07ee18cc1f7832e837f06fc12c81bf1a6e06dc0df8277112e35846608c63002628fa12cc1e503be10041f782c5193201fc1f341bf8c560fdc31983ef05ee06fc03f82590d7e19343238671065f0e1c2de811084b30bdc0df807f07de0fdc31586330b7204441c381c18d7a19c440641bf84ee06fc0e0825885ef09dc0df81c108020fbc16281e503be03f412ccc8118f607f663782ab04b61fbc89487f503ca078c50d8a63269e30440058a80838300ac0188c11190231ec637800f14c506fe132862b0c7a033c26c840107de0b1413b81df03c600d4279814f063e06fc0a8853903fa0d7417581c105ee0e0c12c917b1a5e34cc2c88d4284b31f7c3f0913b111a09646b589871ae10bde13282f704221f7c89d82591aa635642c98cd685ef34bc699859319a10bae31586330b720e0c2db41fd8c5618cc0888d2d0b6d06fe18f8265036e09dc0f281e303fa07dc03581bf04b61fbc3fa912922ae0bec8bd81111a5e09fe2bf917084cb0ff41fb840107de0cba10bc1df03c610b42178150837f18ac31e80cf09b210041f782c507fa0fdc6a98c25240e12ec15882f6836f07940f083f708020a741328021194e031403c8077036e06fc177844d08020ff433886470c9e094c341862b0c7a135432a80a30e6a09fc10b8d971ac230cc6c08d37096e0aa417b421784fe18ac31e84d505d6085a13fc27f18f1085e20083fd04a60fdc1f7831d042e0bdc197c2ad0562481a17bc1e503c6272c49e803f15a90bbe22e8ca685d712fc1448d76838307940ef894303810a2625a84bb190d0a061ff825a836f18ac31985bd036d099620083f7094a0a7205fc62b0c6609940428db8815b02fc056427f8c923272125c1e503be4a7211cc381187508d6315863d0c9a136a118c04511a9085e6128c1f109e30ca109c62b0c66191c5e186bf0b7506de08886390c56077c1fb863d07de06da0ffd1bd0bed06fe31c862b03be0fdc31e863307de1af435f85b7022206de3f28386833f067c64c8c7b035b0aac25a8b34833f12dc9768b35055234da0c5c0252259061e1e38386830b1ae467a41818bbe14da078c239062603c4102417f8c86085c182417d8bc61c620bdc6bf078a0a220bcd1f700e5057e30186288283020c083413d84460b9c11241218ce2305208fc7531096182431440f180062b8411140ed80664d22075c64f0449038679a8f39096a3cca055c56b0bc218fa052c3c907860fac1f4831d0d720c22034c3cb02a9019e013814e80c70dc4696405f80b2405494690e480b3015487a8597202d01562c98591203d0146409885b0b35013e028814100b2009402781d903ba075c470818b00aa038c004405b883a111202ac1d9009e075c02881dd11c2018c4f4805913e6062c01280550c3e18741f183df0c2e00e44f6805f107e01a402d806680d3033c222882d0fda08cc15584c300cf27dc072800880bf013c01c805113e6209c30f861d088d0166028804f00aa187c1f181d903ba075c01c805f00b223844f980630f7a27a44ff806713ee0e248fb82ef13da27ac03486ef10fe1aba034c3e307be08cc11a82a904fa30f2033c1dd03ae076447082550c3e18740338a05079a01a40d1828113d901a6442880b088a016e20e805a80cf187c30e83e30d2e2c1c556405f80a205040ec804f03ae) (q (ReplayFast.packedGroup 6 0x9c1448216880b352c6bd8c871b160da42f442898b620fbc1fb85af070e0e346b192470a3a0c2c315875108020b0c0f281e10512309466b881518a232cc006897a85131afc2d883ef07ee16bc1c38309063e0e3418585070afe07940f08289254232941b48c6f23260f7e40a8c3e851316c42d782a916321f8c3ef913b0512471c14d83df22be30ea1efc1e506d2306c08589490e16252a14dc5af0a0e27946108c6a842f07940f08d2719a2350c1b48217102a312a10bc30b232632b204bcb5703be078c04b853902a200d410b8d331a7a150c695421783c6077c04b853902a2009c01a800702a60c7c5ab81bf042e0d8c1ca829b1ad6150c6a543959942150c643436383ca078440a429b83c6077c29c8151004e00d40a9831f06c630e4634829b16310d8e2a18b1918ae30a414dd15f0fc50a268a58a3a842f10041f782c303ca07846ac8c9118620aa458c87df2276085c12f88150535085e0ef81e115a2063204bcb57012e085c144800b0afe497c6ac42898512025a175c10b04fa24c214dc3fd03ca077c0f083f708020fbc6488c6119d20aa408588e502d623f2144c1df03c6000c0a7831f00160a248978c908513002c1ef4217801615fc92f8d32812f078c31c862b03be025c18f92a6842708ac0fa4097837e07940f0881508020fbc5ab82c30afe025c6488c3f084231ba04bc1bf0ce618e431581df03c6025c27781510ac200242aa821308de085c20a409783c618e431581df254e06fc5ab857f094e11c4004842b006a053404b828916020aa48d48d58851307942f08d4a812f34cc8d48d2a812707940ef81e1012e1b1c1448aff0126287a144c0d101aa2ac20dfcb570afe18e431581df03c218cc20083ef03c604bc0df85b90b6e0bac92d92650132001c03f8079063e054416185550a720a241b1851d053614742bf8395080a142a1cacc91072a32fa202c847234a2544234429b88020fbc1618d3318f6312c2858847234a0a6a1b1c57f06c61014699436388020fbc161857f06c60e54648840599b210121cac57f072a356462884218026497a1cac57f16321f8c8ab918d08ce11a425380970a22317a1b1c57f07fa0fdc20083ef18de32d46208b190fc6455c14dc46708d2129c04b42899b22354c6978c8b0ef62c620dfcb5703be078c27981bf1aee34bc14d802d02a2053c29c8513063e0cbc002807700da316c616800d05110a6e0ef8b5709e606fc6bb8d2f1aa604bc31e840107de078c14d82c319160aa41b185390842053c18f83951601108609784f3037e18f414d840107de2d5c1618d2f1aa6322c15483630a2614e46bb857f03ca07840f180070006009c51d8c2d18b6108408588cb11ca04cc49f4363991635dc0f281df03c621240a88007004e28ec6168c5b02160e5449e41bf89e604bc5ab857f07fa07940ef83f70c7a10041f781e3037e352c903836305360b0c64084b70c2e118c261882f0a7244f4894815302a2108c18f8027041e3094021804511a5185e0f281e108fa025c0668c5086c70fbc1fe83f716ae100490384f31a96077c0f1802d02a2053c29c8513063e0cbc002807718a232cc0098289998a22c20dfc4f316ae07940ef840107de06fc1b1828918ae01dc269c2c50f710a2614481df09e60d8c0f181bf005a053c18f81e51972134c081829f0c232af454b44d389e618ac31e84d286c7077c0f181bf005a054429c8b570afe079445b8b1b02050cbe01681e503be1ee419780fe851306fc0168b57051245dc625428996ae13cc69581bf08020fbc1628b57180e077c01680cf03ca075407e807f195a0a2466841bf89e6077c0978b570afe18f420083ef03c60a6c16181bf06c634ac57185391092054400380271476307c625800d16110d8e279857f03ca078415483630bce119c23e8097019a315a2f3c82f106e44a48df8b19238e11fe18f835d24e10d8e2bf84b708d20bdc41741bf837e04bc2798c8716ae31ec6398c030afe07940ef81d503c2078c6378289187e0334010847d1476119c003883702a2053c5428539063e01b460842898afe06640098779064e1ca441b87c10f62119c234919102ea120423f84b306ba0d8c0e2932124ea0c2c40891750ac604e20dfc40107de2d5c16184f303be04bc2bf81e103c606fc643828906ba0634002800702a214e42898bfd103a46942cdccd908cd0a26097840107de2d5c16181bf18f6166c89e85e7063e2d5c63d9129051208422f3c4f3190e077c0f18153029e14e4289800317f9166e3f7825f05130aac64c41bf8c560fbc0ef81bf0ea218f4279829b16ae15fc31c83fd03ca07840f18289031a0d742cd884902a6487c215831f0bce17a425b91bb05521efc69e86e70eda0b5c38245e99a560dae1b591c68bcf07945718d2b0bc3315c61482a9021625022cdc4f303be078431e81e30a722b8c69591c705521fbc3fa91290422455c18f8467029e019c23e80970006322462b428983be13cc0f18005000e054429c8513082e10642bf847d08ce20bc41b913d087a11741448cb9150a30a20cfc1e503c6067a20fc1e503c224cc523896101262c2a144c2891916107c64c426984d2191a210cae319790a2614484208b3310041f782cb17f113be0038cec820b041420b44c3896e21d48a684628933124c20a445b8cea09c2222d1e101b910be006927c885b) (ReplayFast.packedGroup 6 0x54400392a7063e2d5c0498425103e208c8c4888d23720e5c35e86790702478c436829f042234f21d7c1e303be18e420d862b0a0e15540a88027000e4a9c18f8b570126307c61c85431a52207c4119189237203cc10891e91875084e1d58093076607940f087e91476333413b82128757024c1d981e503c200340088c450fd233321cbc1e503c203cc3bc800d002231ac3f48d1e86d7000c20b42eb8a7222c2144c51d10a905364b6820c825f124c3e440cd852228ea05ac47d1135025e25d922e812b07940ef81e111da24240b68974812702d404b81df03c62d5c1758007029e0c7c04a80770126354c6858d2f197a322c00b912e812707940f08097025e0254066847d05d601dc31e862b012618e40ef87e503c6001c0a8853916ae02d41fe83f708020fbc0a68cfd19a232bc63d801724fa34ac279896f1a65053605a814d0512340400b8cb2851302d417580930222077c0f18007029e025403b814d05120b4618f835d06d50a2663c801718dd05360f281e1012e04bc04a80cd08fa0bac03b863d0c56024c31c81df0fca001408881e3000e053c18f81510a722d5c05a835d05a213cc144806d072e053463c83e718210e5e93e8c8085a30b4466b8a291ab10b461b58c7312de324204ac2eb03be078c003814f063e2d5c04a80b507fa0fdc20083ef189631446238c41002e0b448978c3e85a302541758b571896025c04981df03c6001c620839718ae13cc1f783f708020ff405a8c47002e316c0a8853905a20bda1cbc3ef07ee10041fe8095016a311c00b81df03c6001c0a7831f02a214e4002806d07ce3032175cb57012a025c097809302220d741cb82eb1476315c6258c5b18a205348a18c3e85d70e5c04b81df01262d5c04a811106ba078c0018849029e14e418f802105d50e5e04b81df03c2024c0c7809503c613cc01a800902a214e41cb802118b50e5e005802105ef31145148c5e85d7315c6258c5b18a205341978c3e812b2d5c04a850b16ae025400282f685a3077c0f083aa812b077c0f18095005a053c18f80b5012604441fe83f708020fbc17d82ff05a2481c6128d010456003431842d185a233f44278d1285a30444161c35d034f00540d34095816a024c088835d07be02546088c79190200340d3c27d1b1102561ef80b5012e04bc04983fd03ca077c0ea81e107ee10041f781e316ae0b0c12980951812481c6128d010456042c49388e3118e23e448d89190b920e5c0b685f105a20abc0d381c302b61f4204ac401016a0ff41ef8b5704a60fbc1618405012e04bc049811106ba07940f1809519fa30740a682a90216341448d88cb008a113449c409583ca077c0f0827d04ba1fd43cb82eb183e0aa44988a7f1426025461742eb84fa18ac0f281df0c7a078c08582eb0dae23ec464891901ae11f41d7804509aa113420f4405816a025c09781e508020fbc6a98c8b1a162d5c1618d2f05520bac61683df803a0bde22e819e853709f48ff42899a9617a464340b5812e04bc049811107fa077c0f081e30046080c103823d25e20bec0a9814f2616001c016818f147602d409a8cdd046b32e40cc8c56816b008c04b812f040608f497881df03c6081c049811105f6053c016823506ba02d46168c1f029a309211acc7b190230446378c99001e2fea05ac097025e008c0ef81e3040e024c08882fb029e001c51d81530a7202d46a9842f18a102d620083ef012e04bc0118203047a077c0f182070126044497882fb029e00b41618007147607840c7862b0c7a054c1fe930b09aa0d7411a8d2f18b632f405a9350846b07940f084b7029a312c6d2810b11d9053625b82a9238e0bdc3f74097812604440ef81e107ee0fbc04b814d000e063c1c386bd0cee085c23d414d812e024c08881df07ee0fbc0f1814f05fe053404383870cee124c23982352411085e11a8646837f2af43f1414d812604441f783f703be07840c783870cee11ec0f1814f05fe054404b862b0c7a136c2188646812f07940ef840107de020c3dc8b570589024e0f281df08020fbc5ab81bf0126020c2694093837e2d5c1fb83ef012e1afc2d885af070e0c242108093000e000c013814d0511024e5ab81bf012e141c27985af0d7e16c41f783f7070e0c2418f84050842085c2bf809325423204652836905363044036800b003231bc8e18c3e853707940f08c6f001e470c1ef4093812e108410b8b57037e141c27985af0d7e16c41f783f7070e0c2418f840508020b0c23185e1001201f4237847109de0aa458c87df22760a6c678809289df3094628800d09dd178635f85b107de0fdc2d7838706120c7c00584ef83ca077c0f1877711622fa43f18211041e2c6406b80d5184a011446244638842085c04b8b57037e141c27985af0d7e16c41f783f7070e0c2418f840500da002c0f281e30c6235cc4584421842e025c5ab81bf0a0e13cc2d786bf0b620fbc1fb838706120c7c202838d08020b0c2bf8c7b1a4e33446a18369084205342318c1f09de142e00e842a89df07940f1800500fa11bc238806b1896483c049446386d2118c0048cad00fa003c8e18c4a88c70da40058463098746f46104463801607940ef84631206035c5f44463801603545f4442183ca077c5938aa301a2256210bcb57037e025c0ef85af0b620fbc1fb8387071a15fc0f185391092358c0a8851d000e))) (q (ReplayFast.packedGroup 6 0x1fa40ef8cb918ae042c55e8c870fc600b4040895b01f902562008b5707fa00e41258253012607940f087e900da10f40fb809518ae00043c9833d013902562008b5707fa00e4125825301260ecc3158633040a09a41fe803916ae1004125809504a507de2008b5707fa00e41258253012607940f087e9046a0a8c04ac095026b1afc0ef809303c605343bb829f0fc6083c0fb831f029e001c22d4095812604441c081e503c210045ab83fd0072094c3f483b3040a01b4315863d055e135409a8095083a1de442680f3194a12dc6d042af8222024c31c862b03be078c10bc67b0e964a9c17f8216854708145ab8093076618ac319826984d216e42dd808907021662134c96d0d7e024c1d9862b03be18cc0f181f7041e083418f829f029e49c4003838104e219ec2de424b817e024c31583fd03ca077c0f083f708020fbc12588e311f205ac3bb891f0fc60e0498a892f04d2346c69187431a2509a6315863301260ecc0f281df11f20784471816b123e0e040b689270b76078c036843d041e0c7c0a98513101d092e036809303ca077c0f081e30082264c4d6824b0fd208d40a6820501a230fc0cc8c6e849734140a68205253102fe036822b08022d5c1fe803903ce094c04983b30c5607940ef81e10c66092c02088e311f21ddc0b5816d123e02fc493424b81260ecc31581df03c218cc0f18993135a1ddc0b5816d1386271405fc3810b7a19ec04480be840b077c0f183e6826b18ac3198c910b72364462f84b70216025205fc0930c7218ac0ef81e30fae1f8c107820d063e0a7c138827703ea0c2c98f92a681334a54025406d817e024c1d981df03c6081403684f3006a054429c8135013230fc6488c7318de2a14006884d24be03cc2bf8ca50702044204cc06d006a024c0408099001104d60ef81e300da00d40a7831f02a214e427980bf01260ecc09a8ce719e632a41d58a8524be2134448857f0a1a1bcc088851d0a461bdc17f82fb0dc233ba09ac205012602fc0f181df00da00d40a8853909e604d46208cbf001a497c2bf859502220e046644135840a024c1d980bf03be078c0368035029e0c7c0a8853909e62d5c1fe83f708020fbc007813518c2312c17b877718b6497c3f182110112165414f91e318d504d605f800f03be078c01a814f02a213cc04983b30c5607940f086330216066447088c311d600040ad815d08521e243c988ed0096026c04e84e105b211f48cf85b9022223c498a82fb0b8a23dc1ec8391107101b6102806d18ae32e45ab806d01260ecc66e81991a5607940ef81e3026a321c01680810f72053c14f831f0c2104d65ab806d019e04d211cc31f0c61081601082a2817f01b405f8b5703ca077c0f182051a5630a40138067063e007403582270c61081603680bf03ca077c0f184f3006a054429c88a301260ecc60d8c3124be15fc2ca82390221026600281df03c600d40a7815109e6024c0f2824b0f7210c4276809905fe09a205fc00b017e0a8c1578205181a005460e42af98ae005468242a3812601ec066420588a6067a05fc00b01260ecc31581e503be078431981e30fd208142798035029e0b5400485b9017e2c44088420598ae004c65c406d812607940ef81e103c601b418f8067054608141578c1d0fd20e5a157c017182d0a8e0ef81e300da0c7c0a98539084a208c3bc821381260034008800f03ca078462087e9195508160ef81e300da0c7c175815280db2d5c1028cad16ae0814036800f042631ec3bc8823084612fc69b421380da003c04981df03c600b4040824b02a2129c5f9420580da0e5404983b30c56077c31981e3065e14e4424815302a2001c0168213192218a4637800f0ed244a4108820f053e089c11591e318f216f410282fb0725084e197806d04260ebc4118423097e330425785f303c6077c29c8151000e024c31581e503aa0fbc00787770fc60844107829f05460abc06b80d5045e478c1e388c50ea206740cd855d122e1d5c37543afa3722a148bd8cc0865f01b42128823065e0d0c5428cc0865f0cbc5428c6e80db0ebc5ab81df03c601b46088c1f07cf00b4954832e80db077c0f1802702a214e4036800b116101b60f181df004e054429c8b57012605140368c7a84b318e431581df03c6155412c8c30875f077c0f183af0a7221240a88007004e305c5ab8c1f04260f9c6068abd002606643f18be50422035414f83c687cf033404943af96ae0ebc0138c1f068630ca1e9c81518190ebe04988b10016002403d83d3072f30340098c168427024c1d9821307be306a109c0930766077c0f182130a72054c0a8831f000e00b463983970fc6472421184a7096e33b4671439796ae024c1d98cd122f633aa109c1df03c60e5c18f8213000e053a1cbc09307662d5c668832f18e60d0c675421381260ecc5ab8cd1065e31cc212881d23d620643ea878907560e5467381df03c60c7c98f814f0616000c1098c450216012c10580dd097e33aa197c09303be078c0168081065e0c7c0a7439588362d5c04983b30c7218ac0f281df03c6141c2aa92a702a20c7c0168027072a334460d8c73075633cc2a18d29104646e41088bd717c90e560f181df0c72106c31585070aaa05440168093075e0e5c2a1839507ce2f9425f8dae87cf07940f0800d002231a43f48d1a872f0ebc0f181df0c72106c31585070aaa) (q (ReplayFast.packedGroup 6 0x111625f82b108891e5e27b83c68ef749dc0e2476d838e053a3b3c4a508311d6e00b8fb68ea70a7c3a8c22b00220532398c27d002a34fa034c06903a51cbe2d184788e331fd43e281768e1b4094816859120751c2e34686e785e20a7236bc3c901611b1e30088ae84b305440ab857704b10a8e01682a28d17193401a8807226215441fb898f0c02187496485a1078d1a1e1bf83088d070dcc555463f89764cbc234463d8e860da415585268c730da42934243847e090c1d9463388aa1052315c607082a13d42e4461f80221de230ec517149a146a30dc6b70a62178230bc02b0032067c12792690c23114c015806e8bc3178428b44038832105c23e84028be346dc1064045808a45922f4c045172d178602291728ba301145d545c9808a46c2055c045015517160228a148b830114988459f808a4c1a2ccc04514551576022930489e7011496f44ef808a2002276c04523f913560228b2c89a701145c3448f808a123a257c0450b810a5602282948437011410d4471808a4b2a19fc045067d11be0228802852701141494463808a1742220c045257510c60229250885f01143e34421808a44da0dec0450379107e02287a6880f01148e84405808a1a2a200c0450ecd0ff6022875a8163011405843f7808a1ff21f7c0450b3d0dd6022837487cf01143dd43e3808a22521efc04510d50f660228c7487af011492643d3808a205a1e3c0450c7d0ece02284068757122c1d583af800a11da1d5c449091610521cbc493000e000c676922108290e562498b4c872313346764363817204b21a6c02304064cf46de84170d1219bc2ba86d906aa1c1219ec871227612fc15692cf04b61a9c8b3432f81061bf217fd2471bbd0bde03f81cb1b3d0bae25b8be4855f150c54d42a3838e1fdc134c15104b30d340b3424b80062cda11ac539045f19348ec422d80622cda10bc59124bd02a624980a919d9084e2bf83b0840b00740c541f7896e11920f2c0370efd078e25a8b0283c3124c339868c83bf164423341d584fa25320dfcb9905561da41ae8aba833f006c978419d8b2e45ba0cdd2fd064d05ae00b925e82b7143c211851d175d04c613e825a822335f404e41058b5e124c68440fd8b620f5a066c4a7036d02fe3268bbc812b1aec90440938d7a0e04184406d870249c2022c093008a0e040888095017e01b421e80930766077c0f18007011204140a840bf96ae024c8f1840107de002401682ca812b025402280930702484c18f800b000a478c14f8a88808b0114036843d03be078c05f884902a605440cf831f000e30ec07e80cd182d03f6036843d1092067c02281e303be05440168c11006a30a461c80930766306c0f2862904b216548e685431586034c4c140cd808a024c1d9806d087a067c60d80950c5618cc2bf85bd0cf603343f18211053e09d41ae8363238a3032066c1e503c22af41e940bf808a024c29c80bf000e000c01a802d004e30a460b80fd019a303207ec01307c62fa205fc539012a0114036843d03ca077c0f1814f063e03f461c819f00e600641138c69017e331a07ec1df03c6053c18f813103be078c0a7831f008a01b421e80fd0fc222344c38c3b033e006463581bf199103f60ef81e3029e0c7c04a804500da10f404981e5041e45ec1088227053e01cc608808101f904c604a804500da10f40f281e31866067c0398019044e318c66080bf837e083a04acb57008a0f7c60f4045842601b45ab8093076618ac0f281df03c218cc0f1809519a202fc0218045118623140b6816b1b4a2364467819d189502fe036840116ae0ff401c819b04a602fc04983b3042602540f283f7195a369462581d50082159c098815b02662474492831d0db21b6c360892b0fe224b20eac06d017e2d5c04983b319a218ac0f281df03c218cc0f189ad02da05ac4e289c3033b0e0440a85bc83372d5c04983b304260254036843d03ca07843f48c4b195a369400087930f5a36f4407847d0a3a0274020813a812b024c1d98095033a066c113822b199a01b421e86390c664cf497a880e833b01b45ab8093076618ac0f2863d08020fbc0f184f319ba08146398ceb09b60b2c25f82b11396010449e419b812a024c1d986390c56077c0f1819d19ba08140ea92a701260ecc673831f041e33cc3f18543231a066a0eac0930766339c31c862b03be078c2bf8111070233dc2c8821719c5067604983b303be078c01a8151029e33cc29c831f041e1f8c3f0918d111a1bd40cd857f02220e0467b874319d5066e04983b30a22339a05fc1e503c2078c47180411325025604a84f3017e077c0f180350472053a09ad295008d02fe0368093076618ac0f281df03c218cc0f18043008a230c462816d02d623646c188ce812b01b4049862b03ca077c0f081e3017e0254021822f008a08b446188c502d6233c1c0931511be17f41df81351a0a1fa411a41358eae01b40ea8441087e04d46648cc10e86331a09ac19d03361baa04ac03900da10f45ab80930c560ff40f281df03c218f420081e30496094c3f48095008207dc11a8205054606640a68135187e0a7c6de886311020abc26a41f780da0254020840116ae0ff401c824b04a610f40fb820504d10a8e620810b18dd09a60f181e103be26440a6800101a21eb4637813b0a3a203a0fbc09508022d5c1fe80390496094c04981e503c2) (ReplayFast.packedGroup 6 0x481433192189187140c20a48b7806e19441104787849e11741a64575a69e44ac8bf43598c9a113433384510aea0d62088c44d02210cf625f80050ce61264249843d067a48722fac0050c350ca637683bb067617d43c383288beb1bb42fa4785946229643768a5e807f0b4c01f8d6c87970f2c1d9430d89d2157c2e58785061a1baa118c8b70462259245bc043007e27522fac3bb0be91d1e1df8746817b0e9c05e489780661afc19a8897060922be1f38414914719dc239473b89160f1a204c677228e4c048cd84f708110bd617a82528dcb1cec36e928f0dc91c7635a86710e39225e3c69270875713141d5478f865e020c23884c719d91e3609e822525221f92315c51b0a3210ae2a683f98a5a0f1a063c0c51a1a031a14bc6430dc1098e27b850301fd07a623e800b0829076e00b8dea82e7131c23b4111887201263158436808f011c0248b4b1a91011e0248d49008e15446ab40db8a621adc2088ba1082d01260248b39009232c406d801305de313a06dccb10a3a2d72024c0491845013e2be84dd07422872024c1db03b2012428e8cb1001e22ba024c049189e00848cd84170832354421e847d07f2018c63f404983b607740068049087a2f32024c41108fa07640ee800d0221011e023801d085601246a481e9009e207c39480db1aa221d463f89111186335206dc07d189e004c658404f808e0074013804f03d207640eb87c32312036c6a8856119aa05cc079835d242635ba06dc047003a07a40248d4904c633544888c7f096e036a131c1d903ae098a023c2971a4a076c0ee8c23112e002c0118cb119fe08ac32480471aca1e343c786b90f621f8c564820f0616325244bcc2303b2075c44b802d122245dc0048cd5189e020c463489798fe01246a481e901b612fc6af40db83ba075c06d91f5084d0a5e14b8cff0bbf008c247c03309dd0a5e32487d51ac907a60248d490a8635a209ac02309dd018e0169176809300d459b88491962018c66a81e90091018e031814b1962308c0e38c7f026a308c00781db03ba23243b48c4f0f16225c023822b19fd018e2a9854b0a72177c01a80630906313c4648c7f1222008c4518cfe80c7075c0ed81d91322141c66a88c31aa2018c6b78595052e26ea031c48f03620e9c03145df916e2d2c0a381430bbe4c2c1f583f306a6345c1c383008bbf154c0ec81dd03ae0074227898d16a617242ef849f09fe06cc4704049984600d400480490a72230c6a892f918fe232403e8c4e9193308c01a81d7001a254442d48c383b2075c2c992d91115012601a800903b2075c4618c4f009231fc97c88c79aa2164c0ba87c3101d012600681db03ba075c42d8769094e1e2c21a843d0091230e0ec81d700ee01f463f8d510b2605d43e1883322e2357a09ac03503b6077469284830ca2088c6278227001a04d20f4c023004207a467f48b7806a120c62788a319fe008c1ee8d6503b6076465880130a4622be4af813a914732c401a848303d3313c00a81db03b207743b4832700021e2c3ca87ad01362b2495881e90a3a011c5a98c22905b13ec416489f8a861432168c30505a20c1a44ec57f15c50b061608336912b13fc34848818492080a43fc079032903c619580f090db2e248b8486ba392455c3bb800b1815029e12380a690cf181443385bb05ba020c07d85d908ed219e3028db290b7042c5508768907b1af441e4859810631322bdc51708764b2430085d7249e0f1a1e0c57b0781213e33a8c5c891f01f4247484b8c0213d41e345798af21c12424c01d25f62ce44c683f10ad6177c3038347078d210e28e8ba2907f004c4bd47fb8aa6132c21a44098cee11c420485ad08f1029e32791390052117400e87c900de13fc3b080e3014e1fea10ec2b9043920f61c08765860e1d9418446c58b6212542458491010e14a41e388390c16183c3624839832a063c1d091ce906b2d2425f922c905b03bc500482792fa453c300849b004212641a384190ae648d41e3476586920e4c31d91ef01610bf617d82fd1829012e025820c85e719443b2412585e60492138c085040f19d4146920504e609c410391c105ce1f9240cc16101b9205e04484ae902b00d421b404b81aa012a408c5af0a31203e00687288b8b18a42e2933a90130c24180864507a609ca403c3351b75200e18392b50161200635e808524ca166444c47ff85d248e2397c6770e5d1b2e0ed85cf02661b2a3bdc8a100862a9a392c35704a5068e0d180d7077a1dea2b3c37b0e4a0f3418441c5877217ec0e2448580820cec2b384848ffb0fa41fa82c88ff70ba409445e98c02136228ac52d0822145421484190a320014322847914cd15b634692c70d210f9623a800508310d660899181255a000c1ac8afb166d0f862b683c687bb17a40c2416387ba0f841f2926f02c51e963d292790f6e21841f08484822b0e6c08a47f18bf2138c41e479183b217543c885688f0b157c43341c38f0a070a3f6c18d0322021c2db47eb8bf61ed22bec89f12210e7e1d0839e86b715f41ad87048fd33cdc97f90888fcf183c8cb47e5873a0f0c1d947d58c9e00cc3e8c3350d7210c432347c7804600dc32882210eca4cf410183c90ba11efe67683b107b212623ddc529078d1ee63208b168f5f000c003847707b211e23d3c4b5055646ea2e0c5310b811dc62a187708f470fd41f482cb04d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c45986ef046608c409989df13c627742f985588207273c5c18133146500fe8a486b50e6a1b741aa868f00b60a54338868d01820e9437f88dd07ae23c41b1835d0c8e193c17e8659101a121419d86c10e0e058c38e857f118a17fc26f848d0aaa36a41bd83b3059e0a1c068814324ae033c069803f01ae22b440281150206273c0998b8282070ce4081820b064904565a281331399040e1db83bb16b500fe52a8a6b14da29244798a5d144a269c2e685f90abe077402187a5007d035e3bd811513c5034e3ae811716c60764442887d0ed60454272861311ce185409985cf0fe2279a068c1030306076406881330b9e071427288e301a6035c3ae85fb142e21ec44288870072201427582e303460ce40ec832504161aac4a481a502310b8e5b88b8f0abe1fc20e2c1d90eb20e6c2b488ad116a22e445d8c3716c60714355833917162dec58f85f9231e1d220e2c1a317160efc54c41a3876e0ee41dd8a9081a3184c2b488ad116a49d461b8b6301a1060e0e281a3149623d45358a2705c628d20b1c609174d016e35a867100b6058c38e86091751058e02d86b50e6a1b748a483550d1e0e94338868d0dfe23741eb88f106c6191c17e8659101a121419d86c10e0e23142ff871b0306137c2aa85071b52058c1ba84e50c26173c2dc81430c2a149442b8853172a30dc5b1898b16b200fc4f146158ac6157c4ec45b9820616e2309cbb917ce2e144c082e3168d16e60ec86c10b9e034c17085fb110a1e0c292855f16661c8c4b540d3959a2eec4c58b5917fe0ef4069855f0eae1faa1bac5d50ad222b445988b524ea20144288c3706ea2d8c06885250c2a157c4b48b3124d62aba068cbcb15822e0c068897e86eb050c1e283b3059e1abc1ba8b4511b62e0a1bac5250ac6157c4eb41638d820dd40a183c524ae0ecc06782cf022e29545358a6d149223cc52e89a70bf2157c02185cd02c5045e357887b110a21f445d84eb0ed6045c46f85b909c9045e4778231022d16e65378a35077617e434b874886eb1b0408181c50346139447a8a6b0e46289a0d1c72b11be184c52e8a511446068c4fc41c5915a22d493a8c3716c6295451989ff11e6034606981c480b71ad439a86dd22920d5434786710d1a2374478836305fa1b04383805b0d96137c313848d17521c6c0c180d10b721e1446f88b5186e48a41ba82cf0d5e29b451986ed14c116e639a86710d1a1ad446e868f06c61b2c24686271752016c360868081a31cd4338868d0d6a1b7437f88dd07ae452434783630b722ea4323864f05fa2034242833b08fa1b047d480d10d031a040b4922881a3040c0688f5721d643e415884bb14410346081875522123dbc25b80d08eab1dcc7b084b50eaa23b452a8a2f05c628823b9c2b1097e2882365c7350ce21a3435a86dd0dfe23748a483c70aae191c17e8659082e000c0ab455983b21d643c888e10ab22eda2abc7d30c0a1c721b1c4ff16720d8a02dd1490d6a1cd436e83550d1e23c4338864705fa196434686ff11ba0f5c242833b00b613965da8b7f168225e41718bde80b71ad439a86dd0ce2191c32c868d0dfe23741eb8485067613945dd898b17e22f9c5ac855f09c6010c16f80d500b61e0408b44e58d6a1cd48a486710dba191c32782fd0cb2203434686ff11ba0f5c242833b05c213942fd888510161b2c0f084170b72001400180ff0aae1c8e34d80d51e111b2e4b5898512a6252420e820b0d3642522abcb47169e2ccc2ab804300b5196e39186030e3d17ee27286ae890b196c58243d789ea212c1eb871c86771ad439a86dd0dfe19c434691490d1e0e941aa86c10e0e23ac323880d0cb20bf446e87730e3e1c744788183118a137c27f85fb02860f141d982cf090a1edc57a8afd15d22b7c50789c90eae157c19d8aef0bf21b2a3dbc8df022a282a242c8b3116a1edc61b86af15ce271c494848515b91dce38387d311a6182459083c71b52137c27f87730bf7204c30987f910fa1dac3958aef0bf629f23fcc8210bf6248c3fc8aec904329e44158a709027204c5048ae512462bb45758aef0baa157c410481391f2204c57c8ad9034629f247cca7515ae068c579481391f2237c40988ad0abe49d45398ad324d62482475c8eb11f523e60eb81dd11f123ee2dc86b50e6a452433886dd05fa2ce450b815291bb19c435a88dc8b731cd4338868d0d6a1f4c28b85b891e30f0c05848eb8e6a0782473c9d902662ee2472c8f3026625fa3bdc56902662f9a0c1c1830ee50b8e171877a91c7280c07081991cea39c473787a71cd903464fb88ed01a22882470c5571025237e2e6872a90271d642e68812852b0dec14a481390261dac39548dd8c4617645d448db8672082c1db832491a70f44058477b8672082c3bd45b98ce21cd435a871f0e3a176430281890b7123162ec85ff078d218e35983cc81af218c46988c501ae232a347c6710e6a1a3c35a86538dba194c58248d99f463ec47e88fbd0f4e3f1a315c62b0b560f1a46bc06d0b322572401c08506fe06e4401827291ab164c95e43cd862a0c641d9411f8b6636a449b838324ca1b6c24483cd023d234633b85af08e5233e249922509311c666cd82ad265a1fba279c5f706d21c621cbcb2f011219cc1cb83ab07621bf467683950bae13ca466c07d003e06a454e823a919312d45f241bd8f3e06f441848c78cea) (ReplayFast.packedGroup 6 0x14e400480211d36111478b88b3041e1f8444689870ed640a2459c5c10d6e0c7c98f839d24e20c542a48167162a1dac1c384410d2d22be2e085f5115b008c00445478a8e10da345d0210d7e1a2a44ec64920491d8689384b517a1090e00e841508fa2f0211fc0811e2101ae0179177047e090c00e8761076623041a9806a912b000c442c00b12ed22061f49288838b17fc0e2487d845637e21f0c5ff07c121ee94381948a8f151c269460d8c1a1d32436d1b7041d21a678f84b7204d219625a8c6c90b71ac4984406980d2054242bc06904b1214e7d8801720a5214614691689097044c415c47d0a3a119c8fd925290532d7c3bf87ed8a72129c236462b84fa45121e1c3c3058908ce14682328a03092c5f744c5810e33b437e80fb0fd9112622484c50c561052063c021018d086610c8148815313e428080a8904314c416b83e70821206e01080ca835719cc0f083b103561a422e3c07d0a5a206c2e388051186031a2e3c52d0b8d206e2d885c78c5222bc2e3481388aa1042346c6732611155e2638556875b1a4434681ab875a06aa3dbc7b705620ab484347b79e6a0aac7a14269885209a2315c003000a11dc32084368c3b1fa415889d283a3153c01681d104b11456010807d0f7d11ce31186250a6d0f962ce851507c9115e29683e3078e1e0c28d40d18a5a10ac068862b0c3a10ca214c52908961042134c269075611cc1f184cb08ad09a621486450a2e09a422488050a3509a632087b70871055e134815684e3008c1384637805a18da3ddc6291ac616ac3dd4763803a1d8a408c02d0201202e35f8764900b14a41f147fb9eca3dac3a18f6886d70dac21a47f9833213ca3f8d0f506d2405a038c02700e10fe62b583f888531fc42a68547092e1314214842b08211fc62a68547092e11cc32087f108921edc5a847f18a9a151c24b842b07c60f92239c3ab07c611ca3f2c02100c1108635f8420885f007c03044218eca0d2c1b68377084210ba3edc5db0db91ede00184148f4b0f1c2968a448f3b18bc31a853709eb112420b8411000613d45a8433b8cee48fc432833a8f2f125c29688d10f2e10523c8c44d01b50ede01083b68f1b193491d47858afe4b9a2aec673072a124c1d5855d076211cc002842909311e0e2ff860708e505ce041817288af14541e343af8822106427b83ae81ef127422b80f68f03299c1f341f983f2037207fc91100fe135c07f82e90f39176691f85d910b11dee01a877f131e134a19dc035099a0cec24584350a960f1a3b9c28d12251dae298803e8ebb17bc3ab8759893a18ca3abc6bb078e0fbc2a7851a8eab28b403683a905f91cae1b4872a8e93071c03f84dd031a0c041d392848e8f190c39dd1b9237e194a2cfc0870b62167a395c59516e51c8e0098015001a379a1cec309073a0c121f1c5a707c5125e24b873a8e3f3e3400a8e808e3722041d9456f8106124c46783b1083248d43c78536888b042c222435b8e0a0d6c2b781548303105c0c084148dff0ddc1d946ef8a8621d215fc2b7057e02c43f291688a4b0d2c29246cb856a1abe1b683b28d3b181c07f45538aa618048ec469786da020442783b28d1f02242e240e38a724612035c007000a01c403580e305d2206a244c6bd0612492424440bd800a0e0c49b8b610b6a02f40c9468190721042329d1c7159e2c6211fc23f0439185699d838d2396064a309c00f0c13150c2918b6e8bfb12dc16645fb8a862a0a2fcc2d70f9614e444e45cf8afe47122e6c01900c10f5e1eb83048b7300b408340b9817233921a5c34b06a24c7a0fec4ff024d0316154814c8187030c062827703f915ce25d82ad237515a62a18a8e8acf12fc5f2455992e215cc2abc4cf078d149612883b28a0b0da438c44eb96ee03721abc35725251396009872889bf0aac43786a2890b2df458944438b262c4a204c2bb07650f8e2ce83c687af1e3418443d1806a4c2c0ab43c59ce609f479443bf85ca0ba452b404990d2113c02443bba69a00fa1dbc07d08110e8e006885a873712ec43642f78c4e0bda1c8c007261908ce119891286eb1af42b343638bfa1d1a10ec02f04390cee01a87fa86531aec408432581060e4217fc601267108de1b682368517007c14542e38bb2212a170c5db07450b7e327917c85a7004c55c42cf994e129414c81a9186a198c6248232852b0ad44274233984e008c20c82ff1b7908c6019833502a907763ed820c83b3008c4638dbc8223193408841d3857e09d20e2c56f078d069633d9146834710f4653418982920ba464d82ca8307172c414844282c7141444a41438c923db2099c6492181046632490a0818303046f141178456045613e857481af401c2a1900a81a7192488640d187de2f4a060c22b1e71016e1e883c30e3d00fe01f86b50e6a194a01fd1490e6a19c417e92130d6a1cd48a486710dba0bf437f803f00b61f4c1f1405b807e452435a87350dba0d54347805b0ce21a3437f88dd07ae23c41b186470c9e0bf432c880d090a0cec360871d022a030426f83c70aae054a060d26506f61c1c1aa88f10182035c17080d3019e040c2bf829506ba0e941d98287022e16b40684117878e123491440d781ae0b7c16988e51195045650b802700de001408083e3020718141e2818903a5035e08180d7022a289206bc3390416035c5308a5514da269c34e832881af)) (q (ReplayFast.packedGroup 6 0x19242a8903a9227049c7f48ff511df23e47f7412d825a2454489889711dd11b681c86491fe510a6301812d024e10a448a8917006e2d7c3bf8539094e1924236903a922f141c0968037242e3fc40888f790016497458949158faa04b2214c913025a1f542144913825a225c7f64869824e21a46364241805e0ae412048c198da230492f490f97d22fb463647a18f4211a2486c01500223a541778dfc92171664049490985561d4243ac89d10e9032e01084a505221e7c065817d0831241e01881108be30aac25a88fb03e217c2482d0191efe005c47d490380621dfa47fc45d00e123f6324900e8e1b1c343b448fb8ed2298c479d12903da4d3a464d25d24a521b61ae8bbe90571de45634811913a11a2386c2ab096a0bfe4378da6825b04b4801812705fe37f44248ff910223ff4386900511f23ffa408c12d05fe37f422e8fe5012a036c29342ff825a400c7f2812705fe3ff4386900519c200443c88ff90fdb150c92f4791889a49748cc853911251c367f28649160a400217fc12d1fca004404a82ff1ff2049c324900101b610f44648ffe85ff04b47f2809505fe149e324900085b70a24208412d8c0604b47f988f3024e40f416d902f0b223e2400b85271c16212438645279f12005c2c885270e1b407443290348a4f113411588e3194e40d480881151d450b6e09380db0f960b5c226857f0a7240748a99034842f150c10b41878a864662096c12d0a4e180c0c38507024e192481d870d05b6406c2a8c8f920650b6e424844d1c1200446bc889284a711f43e44187824e180c293812d05b60bd40c380170aa2164412986d9967220ac3e445519c1a407c00e83ed8a86185a129ce0111f2381a0c3c52704560044318812d0a4e08ac0938603002200e435c850705ba0c7c2a8929b06120e7418a859111c6061c1c383ed04a62bdc376925e8aa31ae44718309206e404c1ae8b9885eb3e2c7bf88f91f090b6e424844d05b60c7c1ff88e3194e381c6ff85851b850b6e424844d0d724a6c184839d062a0bd436c8a170226000c58a88e3070d04b629386030259036e29880db05ae10442ff9334825b049c2a88791025a23bc35f864710760b6c3f6801d08ba1f242f7867d0cd6199c1a587048fdb192470447818c92406a16dc22b0c92403c80d82db206504b63c88551024e1ae4906812d202e1fb4702845d0f921e0433e91d28fdb08ac3c0c83b201640ac16dc74305564d3c25a82da825b483435c81270a621f2c16b8b390afe17fc29c85bd191a176c20891a30cbe04b470091531c0d04b62e086b90a622ce416b8549241a1f2c2ff85bd0bb64ae40b38b15045614c435c87cb05ae17fc2de85db0dc60f3418c8c8d082218bc29c861b00422ce42fa812710761e0434a88ed070e09dc172812d24e24514408831f1e2a280c43647918f2210a61ac88ef0d7e0346323844d0cfa1ac421480d108211e4622688490d720bfc702822b194e40ac74e81151076402a17fc44d0b8214c43c8877f05fe10422a8d0310d7e15443f6864920751fb680f81270f960b5c2bf853922a640da293c6030a4e049c7fa8fef11f23fa422688150fda224a1acd2ad23020d645f548f9896a0b32293cfed0c063fd409386bf10763fbc7f38527063e236c2a88fe891eb1afc093853105ae1f2c29c857f0bfe16f46468411089a3fa48a98fee80930074015804891e7192481c48f192da4d3a463c543118d23be324902c91db14c4803900d11d74cec6b188e78afe14e48a948e58a72085a471c6b91075238603d895691bf1adc41d48db8556236a46ec27706ba179418045279fde4cac29348db842212d4469cbe10fbd232e1ae825e8a4f0aac938855106ba3fa429388c58ec222762bf857a90bb3c54700913f1d311f1e18589ee8c071af490445998702166418345478a3a15fc99d44398062151c21c457b8a7218a22a8c0350aa215ec898434d829e46d40aa4127913a180c11e90270f8e40540938543113a180c0598e03069a06a421e8e9b10ba10923e3c89d0c0608f43e3489d9fd6231444e48c78042129454a48c58faa180a461c4a1082123062538a4291730f349a548b38ee6481414686630bc901c600e807102ca0602301c8b30f0e180a459cfeb0c06049c8138b391092147480a889f109a1de400b8f808c07409c3018e030cda409445990151f02184c09348b380461ef601a81108cdb008c1ee46039c06409c7f58649204a1ae40088ffb0456049c30190150a861ae47fd90230cda3c5c01691771d36045480487bd060e0c14196868a8f7b0c547fd8127204619b478b802d22ee3a6c30b8005022a402433a868b0d2f0afc13a468b867e0ddc34b466d897e0ac42f8461796de2bc445846039ff6193401a811100423a6c41d900920461616155873085eb19b417a866681cb006c12783f10c2e161430880e50f79049e45987872042049c10cc64f112d049e8138ffb20421a2c6b188b31c06408c011804525aa18a42eb82cf0eba3a6c81491330e86189c301860503a209640a98f17024e118c10c82b1116b042c4a5426f851e09ba459cfeb0d1640846b1853111391f862e081348d171a2c327889720411a2e7fd90210d7e1a2c2a787e1004617841fc8455093a36f23f0d0250c923faa345d0210d6e408c813853116721a2c7f580230bc11a2e701822b204217d42e0868b202a) (q (ReplayFast.packedGroup 6 0x1acc34881fd05f101be10a806e8bb3002c3df43978c9a0e5a0b7cbc30c9a05ba19dc67710b216b42ec84cd247e00c419d841f086919be00a83b6860700742b7405b8d7a016a0b7cbc30cde05bc00a8011025e372a0b7c83d060619bc0b743b784fa28fa0b7d0bf1db209f41db808302dd0ede85f827d076e33b4249872f0aae192422c90f70f1e10421dbd0bf02df28fc7a940a182de0282181c30305b60eda34bc78f007d0b6e0418ced09260ec4397857f0aae116416d43038c86082434b805b811219dc1c08a7b23c60b9416583e907d647bc02d83030e6a0c7234bc8fb1e82124c20787c91c5d19be33b84f70aeb19dc1ec4559947e07b406244af895e0f6227bc021095d0f661338021092a451c1ec86fa895f01f4133919b228e0d1c2ac43b7978619342a083b71dae124c877883d217a09f43e48e3f045615d21dbc541076e0bd21c4c27d14c50d6e8c2854f065215ac257800704aa19dc3ab86b1092e028c34888d10e6e09dc14e82ed09ee0e241fd866f063e0d6a2ccc64921ed15062d78629267615ac33b85c5000a124c3c187968a7b00ac2e645278c923d9a207c22b16564a021dfc64922250bd632490f0854b0054636426b865a0c1211fc2b10c7d07e603d932482fb007430d40d7825a190c093864f0c9a035c0be81f9047e400c7ff8ff9024e3ff447c90050c860e0432483bb200108fe096817d01ae049c321864f0c9a07e411f82a504d604b4093864f0c82190c32680d702fa07e48179035207a12d42c88f89002e46a41df886884d7190c327864d03f20a9413590372056150c2c8816b1f0909ae321864f0c9a07e4152826b0a86449c41182f5081b005c3bc438f80421d9a135c6410c8607e4818826b1e321d0c324902d071e0efe29c80b084d712d41588b9d10e221dc40e87df22ae2c34605822b003a3812058c081077e09ac196868b060e45a40588274877f00b41848155060a0d4c345438f8c8619048938761103e0a7c158888d1e321bd4040831f109e09d41bb83cd06090a963269017203a407c80c8059054a3dfa191c08122850a9600b816b0a7a150463680170e86336c66f84bb09563c540409143003a38041158a850eee213445587e30a1e1c4438b820f041a14841c7832106460a94375423f8c9a08fc1c086430c9210341df83bb207110361dd9032877f0e043218093063e166404083bf205a3c741a1c54306850efe32183ba847f0e0432186490776406a0fccfe51fe63fb47f48fef11de150c89388232372024c18f859922f608fa0bec12d081a05f40fc864f0a4d0e6e1588b9c83f305f420680d7025a07e432481270fb640cc81c903b0e860e6c78e8081206623ac8a1801d077d0e6e15888c50735090e040868b0d2e0e320fcc6490c9a1f6c80d417d825a103406b812711ea193c7f28ff5265619347f48fef03f237ec25a817d11d507e600e845d028a090c7888539056223a41cd417d8c9e3f947f78ff5265600e40be8e93077e3c44158810b03f21a921dfc5290a5a1904040914303a2103c42d83c682fb008403d80630f3e0a44418836d02fa0efc51e440d825a103406b45f185ae239c3e5440d8c8210343aa895c881b17d446b41b78702048403640d7825a19343278127036e035c477840d20063ffc7fc8ffd11f24012206c64d081a404481e9035203a40bc2c884b5055611a414088f3105d1036326840d0e3a17c481b902b0b22150c0b582f48be3190c25a82ab0be2150c81888db173a0c7c43c91bf11960c2238ed00d201623e4809440d8c9a241480340d7836e049c096864d0c9e190420680d720063fe47fe890d0a8619248008b9b007d035e093812d0c82193c32681b7081a035c80890350556190c324903907760d744768f8881af049c09686410c9e19340db840d0f02035c38e902b0a861924819803f0a3a3e1400b8b6e8e3b0aac09384b50c8619242f88543205a0eec1ae87a704be15fc3f7871d10de2a4a06bd00d2016035c893881f23121924807803f0a3a227a3c0c127025a1904327864d036e1034803864d0f02193480c82ab0c860eec7bf835d11db005c3ba440d9fca3f9c7f98fed1fd23fbc2a184b505562f048938c8308fa20743538691227609dc8bf41b7825a19343278127081a24644769035203a3e2425a80170c9240e40db80da91db049c096864f0c9a103448c88ed0a4f1f6c29348ed824e04b4327864d081a2464093864d123623b447e87db0c9240ca3edc6430a62036c3e582d708aa19643ed83e091fb12d415588eb0a62192481d88fd11b5246e80c90070f0214c430d8b390042380408b8e9892333f947f38ff51fe63fa47f788db096a0aac47ec31f173a21e493891bf11951036327864d0c86103447e86490ed6400247ec64f0c9a190c206891911fa246c324876b2065246e47585310a5a19243ae801d0042382408b8ea091fb1934476c8ed11f92466324876b203510367f28fe71fd23fbc25a82ab11d614c42948355081a084458087e30a72455c5918628881b14a42968531063e345c1ce831d0eba1d5c1a5840d0d6219ba477cff51fe63fb44778fe88e0b1ac405143558e0a303c1aa8304922f00dc48ac35916be1dfc27c9302905300dc4144913896a2fa4546800b0a3a47922a8c59110c911b6232850d085311f428e8410825b180c214812d122a11b409389130f02) (ReplayFast.packedGroup 6 0x139e27b8f4e816b29dc28e80b508310ede35e890a817b07f401d81c10eee008425280bd06770cec20c41fd83fa0edc134cf5104d2149a1dbc1fd038200ec17a86bd1dae05a41dd83810cde42f20fec03b03fa139c73783b71ce1139e3bc883703823b5404b8ed883fb00ec0fe84e709ee0ede92e83b689ef09a43248f5e89cf07f401d8f4f077211ee3248f54877305a401f8843014507f601d81c103f90ede53b888b0a3a14e4125c24b02250eae69a809283fb0eac3bc8837012e19bc33887770fc61af485f8381012629dc60a831f06660cb428e87370c6208441d98b39044e0a7c14381fc87571ddc05e43718d6a0eea05ec6bd21ce454437d831f01790cee28e8a7685b70b6c863430f861e1eca051c6bd07762c1439a921507020dc437380a285b70c7c04942698c9a2c1207cc67125861cd407c921483430e0469640f986e20e0438540bd812642ea01dc5410075016e25f8be8807700ec02d80f90d9a02f47f6403b80b603e401d85a31fd904160098f9481c7020c1d8405b80b602f402d810500b6038c07c8677107a402c0d084f71d3906862c2902a80b715d42d180e300b606841db8e668343038c02d83b70b5905be249826880b7038c1048577002a05bc10480f900b616bc314853909262de4468416f8412038c07c805b0b5e139c803864d0f9d016e02d900a81f3209c07c4075897e0aac51f80750ef203143b4915104f60ee443c822923664b3c0d080dc81f3168c07c886d1d2605bc0098f7882df1de4411884d10da03e40b7815b000a0b4c7f9416f8b4603e4436847b1fd103e62d1816f01f20eac041886d0cee081416d8dc304560cec9a78e9e86771f8c3a38ea285b70b6c1d5416f875620f407c886d0926020c33b8d0908ee15fc25391ab202103e61d5886d0a0e0c0c19d8f7f1c022a140b740bd8b6a2a7c04180bd070603e492a4783897e2f6c37d43ab8b460eac43682091cce15dc2d6c2a90ea204bc6e143ab8b460eac43683b70b5a02243c143b7802a09f41db87770fea45fc78d4783802a216a2d6c3ab002a1de4426882310da216c00282d320210eae1d585a389262d822bbc05b1d2d11ee33b8782875721b445d83ab08d700143de43ab8cee0eac23d84790996263c24b43ab806a19dc1d585a30b5a0f1c2a5844b086a11ac208898d0aee215a45dce991e2a00541db883d200d01d6154807490b71de442d488d909a056a436c5070d9921a670d800f1f31216e426872f9046056a366c03b0cee13dc07186cd007620f48298eaf0d7a081470b800d037e41ca366c16900761b3433b80c68d9b1cbc366803a904b3ac40098f968fb71c8c6e2800f1cfd1d1e8c691c90a86259a366c08301c619dc41e87db0d9a19dc07186bd0e8d1f6e0418ea9040a41647088345868a17ea3a3c7790eee17ec3b3907a8e5f00ec35e80e30cee319c83084f71d56081441e8e13209e13c600681be888f0aac4368774807715d401d43638d7a1bea10ac779042900ee104805b01c600ec75790530fb62af47ca403b8e5e038c33b86bd00763c8c7968f2b042a1d9c3bc91c9231a002c169403b8cee038c35e870710b600ec33b80e3233a41ec3a3821480770aa425f8767239205843bb8a5b084e108c06e80df0a7600ec2788447104a22ec1b186a50e7621e242dcea920b241542a18215097e2a343bc851d001a2ce470847db8d7a038c3b390728f2f3aa40098f8e8e5f082402d80e30cee1cbc3c187859d56004c7c8472f81c619dc3bb872f0f0719348ce472f8fea1f8c792904f0d7a194a37dc7e30fea194a063c07d092a451c37d917701d2031a071c0e300fa19dc0b48495228e1bec063872f01d245da397c57501c51a5e00b8e8e81c720f4071415b89260ec4676857f094e056a16dc01505b505be42680830cee124c19783b10e5e05cc1e3857f08b21e0a071c0e30d2e05bc0828e8901c6041434b816f0f0a005c3bb86bd0ece3baa3c2cecb0b5e1f2c3248ece8f0733e4208416f8f061af434b80e302de19dc0418785002e1de43bb85fb0ece3bd23c2c7811d1d1e0e34b80e302de020c7688781876233b42bf84a723551a5e07187810f0609f40828785157a1fd4324917f0d2e444a3c2c5851fa11e0e08286490d2e434a3c0c16f01c600543bb87f50f0209f48bf8677010600543bc85fb064e1e543bb87e30fae1e0c72d822b041e07d418f830b1a2d1e0e3e4847d22823f6a3c0c6770d7a020c00a87790bf61ddc3f1812f1c7208ac107831f07623edc2bf830906ba47123b3c7f50fc60aac436912481c7082402d80e28e2347248c682d286b71e1428742d3913e2bc469441178c92434a071c71101c60b4c09785411ce6378408b8f6485a739b47a285af0f960ca47808f490a3a0b4a071c711025e038c154866f0ea219dc8ce8dcf0b5e1f2c194852d06b51d86115862a81c704bc388816f01c637242078ecc81c70054071854121a1038e25f840f17d2038c719471d802a005c74147118d7a05bc33b812f0e22004411587770fae1f8c3fa820f063e1c743b088f11cea09f40fa830b157e09723b0c0110ef2208c7a585fb1a52124c00285a88e3b004411580c5081e1de433b821521b51c4638e87770e221fd46ed8dbf04fa45fc6f1471d802a1c5e00b8dc08e231de42ac82151c710be628e8b38842b213441185fb1a52227c0028af083fb)))) (q (q (ReplayFast.packedGroup 6 0x1f8c3fa879301421dac3248e590456083c18f921306ba0974031827d1de50ee63248fd881431fd400e87c9227e186c23e8467014219247794399867613dc324876b21b10cee35d833b037e1dac1cc433b8c921dac865430d81f20fdc18683b90ed61662186c6490ed64302134c2691b2503e601d807501ae022c18685770b061ddc3f187f501f23944868822b041e192418f91132426345c1ae837b04ba09dc19d40f98eee1af425a882b0ece2f94636847d087a15fc20a8649004203e48694583a18e391c48490fe8aef1f2489f847d00021e4c3bb87f50ef220dc35e8577105643447758467014309f4050825c8aef431c3b390fe861b022c0e0830c888f12d43b391c922ae449c3b7846887731aec0df430d8eee1f8c85e90ef0d7a111a0fec0210221022e0fe808b0022005c00a803b01ae01d418680a286433a2c89f8df2861f37b489f8e84861b1af40e0830d05b615da186c5831bd9028e743913f1bdd022e35e803b01ae07f403a808b0b260c343bc87ed05b6226c426847d01ae141c0318fdb0146110c88f430d811607f40e0803b01ae164c283807500c623ec7df8ed9061e0ee487b408b8d7a00ec06b81fd00ea022c3bb87670d9a3f2400087930eee1f8c3eb8779109a208c7248d951b32018c115875122123b8c324820f054e0a843f6889f1a5209f48a083210b160c340fa46cd80761de44268823003a0b4c884408b8116070471e822b11e2439a045c08b0382018c3e48ed508fa439c13e914112c645fa0fec07503fa005400b80110cf2149e741913f1bd50eee018858483fb01d401d80d70d9a07f403a803b01ae0eec01685850a4d0eee33c803b01ae164c01687ed077645dc76843bb8b261de44268b130fda1af428391c506ba0eec86f45858c9a4b82293c03b00ea035c33c8a770a3a148c29341fd807601d406b86cd00ea00ec33c90cd0b0a18243bc90cb109a07f2366c6cd0cf21de441b8fb308f607047d646cd9f5e19e604083b68cdf005400b8e888b67329c25285b28c23005c00a8e6483b700440ed45b5810a142a2d9c455191116b60dd92f28a4f00fc86043cf85960f3c43d407580ea00ec244c0d7075324dc932838309120d2435e812182420ea418e44898ce21af439a8c14816f00ac05b411f9ace16cc08f893724ca0e0c24483490a4d16160e090ba83e707cc4c645779d160bbc6f9447b896a48ba1d5c779028720dc4118c0a812f12ec232408b90923eea03ac47b011600441d58075012e15dc27b81428aef1dac04b408b875601d404b803b08f605a42c28015002e15dc0458dd48b0b05a427b80bd0116378a27bc4b5121d11ee01d80751e0a005c04b86bb017a1ddc3f18f43088e3d721d5c09700ea11ec1fb822b00221ddc3f18f53269e0eac7a0447b80ea025c23d83f71bb911ee03a809707ee2ce4298847a80eb161403a8011002e13dc04b803b1bde19242fc8df48b0b025c27b8075002e00441fb8dec875708ac1d5451784b2145a03ac0970b5a161404b84f70b5a1da4894803b00ea08ac207922b017a432203ac03b1c9202f403a8e308b5b025c1fb85ac8b5f2fbc001877e8b5b13dc04b86bb0eee02f437d90bf081e38ba045c6bb0f92323400e85ef0a161d5c24f808a8b0b12dc487458385de3a1227bc097036f1aec3e48c8d003a1d7205ec95d0cf21aec0db87350ea9025e05e80150022025c27b8e7305de3782029c291094a329c02989da89ef025c05e8011002e375404b80bd002e005401d84f70aef274473242db896a0b6c3b344f78f9211f47828f010d7a164c2338f0904d3455c3b341f390862d4a04bc0bd002a005c04b826903e50d8e43587e284d3274474441f3807602f404b81f304d221ac1b1885284d3005c7e341f3817a025c00880171be2005c4248fbc83d721247234097817a09a40f9809703d612dc2c991ab0022396c00b801509ee142a0f5c0bd04d207cc2c981eb096e46ac3ad41eb896e0aa40f541f383e600ec05e8017002a274474341f3807602f400b8faf03e307cc0f8914483d70a0423481eb105e44a49154545a2b61bea29fc7c910862ce2134c26901790b6e8ab922e84d309a404b8011002a0b6a27bc07b1d150b6e0e08e4105de3b6204bc097105e44a40f88b0c84d300ec008801503823b541778e3c817b09a401d82db1eb602f47b48f650ed244a43bc887910461ddc35e8c8f192612d44158767224e2f946368f450a7e1514274857f0b060e04049886126860c7c61b8741041e228434f42db817a00ec13484f705b5149e39b831c89ef1de43bb8823106e21e427b83b7000a302a27bc6bd0df6435493e84b70df643441588c5922a10b6e3bb90ff0d7a1d9c16d915084d302f4134803b09ee164c3f68a770a3a192401f8f7289ef3d842a18b6f0a3a00fc7af86091e0909a601d826901790e66324910684d31af413486790702024c183831f22a21924273839905f9139e2c98b0887331cd488342ff897e0ac417f433b8ce2218c95942698d7a1ddc37d8779106e09a425b922e84d31de442681fd219643343048fae83fb00fc28e889f219902f60fe80bd04d1048e00c83f125f61844303812309b107f601d80bd03fa070419d864921e21294968433b84120cec33890bd05521af41778ca71c7e0e6414190ef02921f3219dc1c121c902f605e81fd0076139c01084a50675) (ReplayFast.packedGroup 6 0x144079825918a6099c8cd843d0a3a0c3c839856920f50c3e18782ab08ea15a47cc8ff30622386a23acf951fda385c188c00f09850966071805104b23fbc8398825108641ea12cc0e300a203cc12c830f9fca4114439904a84b304bc155871709863fb47498ff31bf63de427888630d723fc2079d03f1f1e3f9c82c90530076150c82d80f3108a462489e84e51a523aa421e826680a3209c071845f0b4611d40438051208e345468890551f2e41cc412907d0a862fa44588b6f24be1de43b487770abe138c2908589150644a43fa88610c8a194c187405181c6117c2d1847502d20c4412c8f9b20ee34746908eb50a86004c5f488b116de497c25e84ad0abe14840284259810e142c38b856704b2411479081c70a190966043850b0ace0aac24983b10dfa33b43c085a5094e3ca42518be3038e00b422c853904b210422b3c4bf055a2f8c5ce854310ee3abc0b0850b01ba042c70b4311862240fa286c54311622dbc92f843d0a3a15fc3404505897e0ac45f14475810e41d47cc907b08ea3acc62982671c3610f400780630ace3cb223ac01308db4d443bc913d1119038e35f898901c50f9e25f850481c7106c1f385c70d7e1504236904720aa3e5c7f78eb120fa2af41b486fb238a3cac2bf80e288db11b42a0841b07ce171c23a850d0d7e16c436286c31f1a413479083690427020c10991c48d871afc3b38abd0d863bf2362cea71cd21b0e3b38205108116c625f8505209a1fac7cd450d8a821afc7f28ff50a1a3c4404186730926200c0d5864702e6195422b84108a1b1afc39d8879073511d681f8f8f1d52416c7f38abd0e8621dc44788a907363c8c04186730b8a15fc8e2924506ba49c418f86f10dea1b0c29c82d720ad0e6e25f839a88db171c35f904b1f324164759850d20f50f9e04386690b6211b499d86290f9614b436284750c0e136c1f384f90f7122ee7cd8ff5238a3ad2450cf991fe64714759487f897e296a439c5430e861caa436c31f086121ae353872703c1200e24985310bea0f9440147038f4649c2295c6bf0a560c5438186e085c30b843cf4311a0a64164188878090c7004c30445478a8e4712170c49b12fa0a44170869290b7001454148578026185a429cf9921063fcc759882110a316548e2431180fa00ec82d905906221e5c421c5950fd9210638b87769043420c1b48ff29007208467647af8f5e10523f5c767157a3ad23edcd9d0c6d11b62d8933b0c5215ac043852d0d8a11b22e3c4950b8e466a286cabd0ecd128e33980830aae125c23b446d8aae11d20d7c02100f2128c0d741138ef2213441b846d00062fbc089847d0a3a1432236c44d166e1dfc29c84a708d91f5e2c8859b8a3a166a286c50d0a721194253822e8ee711f40ea44298a72129c3bc8b6f106e10a4232455389ba071c2a9877286e70ab4398418f86e628740c7479b973a41d23b9c5b70bba06322d6c4bb160515de2268ca68a5f45c425d82ad25ee366a229c3a30b5a31b21f8c00f1f290cde005811085bf1e6c06e42478b2223020bcc5910c7d048e185877280e701cc091414787660aec19b4073a5f6114c1f88073140d048e97d845307e2281c12382df028e048c0bc44b18d4e1a821f7c59706d247121bac3ef06e910ee07883310aed10e62cb8369232105be35f852f06321b8a039c24705be051c03940d181a200c432680ef089a05bc59b442ba446183421d43218e8636b20b7c4390856230a077c031064101ce077807281a305bc06844878d4212c45b14235894e08d220fc3b5090e132c20f47cf8ce620323e6c3691809057e911815f0e9919a62d880870b8915e62bc86688f6b0c240a581908f470c141ce831d07d60e1a391ce81001a37a238bc7db0e46004438b475b8eb6375c00b8dd48eb700440078efc8eaf38b40068ec48eab47cc6e980131bed1d1e707800f1f191d063f187f518011c2e33a858a8dcf28fc55a80c48d9b47c48bd43a989762e4a068c6bf075203441ac457783f60ecc18b836d071908de1bf80850b1e08dc94344ed8aee0ab429c88e90c7d039632284ec803700ac00d80e50011034632680d088af14a422b44e9805a03e20c1c4e90305171e01085c68d97124c34641ab892606aa055c6230155014e00c8052848719d412143598c9a0d621d7c48b075d1b1e15d86ca885714a421546bb8bfe1b1a1c8c003072112be01084ae892319d442843e589220f92347c67b0d1d1126245844880eb079c03a41838abe060a0ebc1d70fd516be0eb87b4875319342e083a88b33193441d43a5863a0e943d1458b8d0e200c1e481b88b072c0c5e2857d894e11f42d74577897615dc23f87188157176c055933a8aef261c439838a8a9b12ec38c4527837621fa260c5a1261d0fde1c58ca316910ea659b877f0a62153427a84d8873321ac37d433b894a329c20c843d0a3a15a2190c4c916a10c3e42084c0861b005c0088dee81ff15f42f1804e8117018c0454075875201d207cc1c701fd028e25a82ab1601022e1c1893700fe071c94483a724b501d603a8679011502863248df4811702840088017002a002c045803b00ea03e435d89070a4e028c1878447064103e60088017002a002c48380f90d7a37c43e4913f08fa3b8476582691dd503e671f913f1dad028603a86790076035c18680f90d7601d419d8399088e1de43bb8001106e)) (q (ReplayFast.packedGroup 6 0x1a742aa414180ba019a08ec54320f5043670b84af1c3903b61c59074809b14e401683350f5608c40e78159009a089c076821d04460d4c321839d076502be339920c8147193c906408b897e0ab40cd406b805a071c0a0863705d20b141bc83c90e9101460168911038e021c0a08637015e04741e1818c807b022c028803d20aa028c035906b208e043406b86bf02aa209489f83991e5505563bc88370f9206dc23e8bc520f9043635f801d0ec63cac37d85e72392302a051c08b007a415402880a31c323e5c007906b01ae086482386bf0eee000408686fb0f5a3cac0318eb11f2e066410884a702aa00142fa85ef0bc241e41aa851d0a5a07448ba81b30eba1b2437c85bd14c908463bc8837121e2c0c83e4155805a0a7c19387950b7204040dd81090f52095c04d410d8ed244a43ba847f0421028e01e808b023e41f435f905500a241ac20d815f0432411c05182831e56052425b82a90a8a0b445a1857f0e12038e234933a8147106c0e3807f005a1c646b1933b0a9e15242d08091878e098c208808f89fe0b8c31b408b807a41cc82a805120d6022c839808f01c641ca047c7631e5612dc00e86d51d62028c82382a90ace0374086808f01222cd2086cf2b020b12dc00e855e81472514082408b807a01448358e1901163fbc83d85930a861fb4571800d1e56018c758408b807a3864028906b011600840318f2b096e01c47cb408b807a0144835810d208e386482a8eb1001a022c79584b70552066a045c03d00a241ac045907d0b22028c636410d81e625147958105a0fa17f483d40e38a7e3fba051c03d20aa014483584a7096e3cac488806309ae18dc005829f05d21dd4162835d110100f6028803d20a21a04028803d20a212d470880a320a6038c06b8f8f001e31b4487859720b5038e01e80a320a6047c82d805120a212d420d905902be23ac3a18225207e1c641418f2302920432051c589007b00f40518155020a1afc223801d20960fe4790913f1d4e038c7c643f989da06dc826406b82fa1afc4fa8335073a0c741f583fb230e01ac1644155814600f435f8051014e1ee482140a3807a014405180d70d7e0fe425a844702aa383c7c6800f18da13dc2cb904c82ab23ac2f886bf13ea00cc19a92d524e20e740aa835d063a14e41a591272636207414f8b0e87f3385410c86bf0d89028e01e811f02be028c08288eb0d7e12d4028841b07f2420c82582ab0e320a0c0a48f2d16860b445e48469a48e2d021fcc11f11d612d420d87190c2a11a42bf86290a72449c40e91eb227621c429787f707f11856417886f0a5e179c276904c8a5f3c849578f2e87f323ac29c854f0a26449c5e083f9103a11f48f5913b234a14bc00286328a5f1854297835d224a3c8238cc52900c612f428982a284d322746364105843200f2051c03d00a2385435f86c500a200f408f90710d7e106c837815f0e8603cc7938283097e0ab438c8be316860d7429c87fd071a4ad416b831c80e3003c2af403d80e2014401e80a3020a035c053826920890b6e0dd85390f55028e05380a301ae12d4621859320960b6c3d386bd1041185e89d91a50a5d028e00e86d50c2e028a386c8f91e5d185e07184e91d65038e25a8616807b01c4028803d1c2e038c8228f95001e1c340df4269855612d45b490770d7a1d9c13491c908fa108c21e8415001606fa071c4b520ea038c13286f181ae41dc90b87430ae30da43d040e38066385c4a2848301e63abc25a8f2901c60ab408580050ae100f603880510de212d43f580d708f6310c6a3882f227a44a4211904b1c3600f49a747eb8fd6028a3fbc0790a5d028e7c68f990a8623e405189b91f351fae274904b1c361fac007870d8c861c323f5d04b0d86386a378c07100a21bc4388c4b51f3223e46218f9b128a035a378c051096a1f5411280d70b26310c242907e80e3014483486f1003a41a4053904308ba1fac0388227269e1f8c388906e8fd71ae43dccf93037e004c1778eac8de3014470a86f120da41bc3098f928f4712fc1568be28de31ae43ea86c5a0863e4c361c00f037d1a0622e87c908fa20ac65387968ca712d42af46178026157a0cdc00d0335041636a8eaf096a0074082855e8c1314fc06b45b180263e4a256c4ad1c39162682c805109d241422b8c0dd0acf47ac8d9881d105e302a2afca8b117a2f92286c29f01d513a62a18912897b03fc0e3807f1072013c208862f14ce13a2257ce1511f2386a256c00f1f350f8e4018493076206ac05483e3100a0f9e22c8410862300341f6430f810e1e0212cc86f26a1084e043850a81c741cc83b90750ace3ca2030c7a30611014612c805101c60c3c109802100660182109c64f1786029c38b821310a60c447f7884320f90c46053871706223e6c30487d521010c462a180a70e2e193c3a1872b1ef23a4c6fd915f0c12223c42b8ff1130e000c436920c842741cc7ca8fed20ee41d475783e706d2084c794430f84b201440718f8f1fce4164829864f014e2f0c708905b001e210a12cc051010e0194112c64f048a00cc19a87d501e6089409e87fd05920c741bc830081e700bc1228335038e15c43fb405181c6014401d86771f1a411482584af1d4e004c2a1877910b6215a028c0e300a23e6c83b90830a8603cc75a8c5300423874007861681e7004c42b8779000a19cc541405181c6) (q (ReplayFast.packedGroup 6 0x10401e80bd00de02c4005803d1f2e2094007807b1c32014c00440b180de0104058821d03ae3cac2fc806f1e5612dc02086bf007a0bb41088fee83af01bc7cb806f007a020402080f51c32033c10e845f20fa345403183a91d623fbc37c91c503322a141ae83670e5231b441b838d0f621f0c2548467061604e40ba8481027e158c0eb421d80de010435f803d20d619ec347880b0b8e162c2bf835d1d623e5c8e28fee8163010401e8351072101be020803d017a02c4020821d11d614a42f884b508be0f4c00586bf007a0e441aa82ed24b2035c1a281e30b2e2f644178539227a108c21e83e911c2009c931833300de0944292867505960db413743e98eb61d1c11f8868868b3e6c256801311c23ad210ec0410162002c30d83d30d7e00f41c882ed043a0d147c988e100263ab21e9c0b10dd200f21e4d16d03c50ea604091430d7e0dfc44c81c7256a13740c685a109fa0e9c220855a874b1afc38541cf87d6073a1ccc2df0d1e169c2ce84a30a56090a1b1d31b141a1b1a1a1c2bd0b161a1c44c93190c820cc41e986608163010401e80bd01610bb6042837f11324ad41d240b181620d0c02086bf05d90d0e02080b1007a0e441a1907120863c9c1b1906e87231afc4fa833524e21a1c1ce92570f56283499f8549063a05f40b340b1808200f404080f5016223ac25a845f08360b140e891330af62fa2058c04100c60e441cc80b1063e4c7c938830b06ba1ca40b480410f62229c1d48f931d5a151c8ba43a9808200f4347857f183222ea1ccc03d00820b6c8374391808200f420d82db01020b1406b40b1808200f435f82550ed249cc51b82db01622ecc8384363a2d60e6a1a8c17f00790d169008e148687010401e841b01120b8210ec089043a142c38b432d893e18ca176c4b508be0bb41cc42ffa4fa0bb63b78c6c8123152404842e1900613da16fc67505c10b6e04483b10dfa124c2ce84a30a520f9a134c0210ba50876044850b092a06943f2836100660e441f492dc839f0fec1968154823b19ec08e41898c4a181c3078156823b25f4148849b106206240644041808241cc0e7906b023a3cac83d803d0a8617f4377907d103e20048c4888b1fdd047601e86790102450c83e800b0b22047492f41cf8082073c839803d0cf602242858e1907b23ac41a2907a839f00f433d8089008241cc0ac800b0ef217ec83d40bb8112450c33d837f23ce071c0c6868301764a22049d3410c320af419a8643266e4c6c1e98304808300f402081cf0cf2024c41e8f2920d20c7c19a821d2089073e020803d107a200406b8093063e19e40868469039e310c23d904b0d9a3cb20e7cf2720860d0c837410d8702251a020c10d0082073a10ec36322f5073e8349077007a106c10e82831e52073c8229075073608fc43b857f242e05842c781bb0751073e83484b520ee41d43a181cf010a035c90b82dd044b2f645ee85390fa61eaa0e7c03320d212d428580091c2e002c01081cf1d5d087683484b5007a106c04080f500c6385c75782c520d2485c28c4041807a19ec044810d20ee142c70b821d208a41d40208f2907b212fc158839b1d5e21dc021c10b103101060869077007a087483a87430112142c70b867b08fe018c1f884af0c1a131c7578f950d3216e47f68ab3157a066443b88f7173a0a7c99b8be50086010450889ab05da1c9210ec0890a16385c01982d50fca12bc0058eaf02fe3ca40e7cbe905b60e8a086c26905fe00f4112850b021a0d442348567039e41bc841904b1e5a3acc2c882b102160b7c8b841cf88d2150c0e78427043a20748268eb523d615921a8c03d044a106c8a182c50016035c90b87ed079108960028081044908762a188f904390b161bf8063038e12f4223818d0c8a177427e830684d30bfc01e803304d20194004810d001600840bf84690732150c83790830a5e3aca0bfd2e5057a1c84345931b06a205fa134c085010201ec06b9217058a09a475980130e223e4a17fc03d01120ec437e8493104e33b42bf84a70f920bfc0b491ab0b764c9c45091a90c5a000c1ae85390b131cb40ab42ff904e00f424985890f921c5c33d85b11fe6412c2c5837f0c86111c17f8f2c8b6316c401e45b986fe111a2c4c03d011233b437e83b1083616240b485bb0c9e18bc30c84da8b1302243c085888b6302243c045898cf63fcc9a083350b1606e48f3803324ce190c2e842958d72162a0a3c295048a193c0a341a38346108a201c00b080515c60098f9a8acf00842528ca7052220c43ff89da85ff0bfc3b4452f8b2214660068c6c89ff135c31b82f71b3a18bc245c5b7009d11fe01680630112142c23f848a89ef33b437e83f5835602a426d43e98cf602241f483f50596460a257c0892651122e33d80890e96290499186250c0a055a23fc67b233e18dc245869888d312d425f8f26888f021403181c709ba1a0c94343f98b623ab2134c2690a86016c4f08f26879341bc1e1c4b51a8d0e6602d8be9096a3c9a174c29f04ee4cda171c80f0ef2462439742c58ee2073a134cf2d09ce41ba112c225210641bc79684b504c72e9412bc51d080508962a181cf09d241c410ec5052085073e3868f26836f1cec2a2882310e906ce25a826917d105963a185970ae10256327809482b3020c8a140ff81fe14620aac3cd2535019e0e38057804e019c931816500ae) (ReplayFast.packedGroup 6 0x316018905320ea2ca483489510de101ae028905320ee3e54063806b1e52111c83480c5016f004c0078eaf016e385a062c77910f203b2035c05120a641dc7ca80c70ec6385c0189177028241141559255001606fc542864310f203bc83a8b9d094e02c2028c0c704be014403580c520b63c8c81f8fe70b2a0d1c828813706aa14f43cb41378ef2213423f8340818b01ac12f8051018e0c04062845f01ae485c15183690ae604dc77e42a388be212420340c584be01440358301089603147bc85950c7a3e62062c44b018e097c028806b060204dc062801305b2485c15142d985b2214c29e886885b300d43f291df1d25031615580c50ef228fc8a88c0509860ce416c887906be0d946658ccf0d56221c7f9932b090e2e7209bcf110b2a04da225c44720e10c068268fe51e420da42ca82ad23ae412a035c05104be01ac180905b1e4640fc2c88347847e4162180c0c70602164422583471dfa08fc7cc4347818e0c042258591068e004c24b84bb047e151424286b920fd125e3ad80b71cd10d1e06383010896164401a8347037d112e2c88f21055a18fc82543458e8e4af2180cf9b0602004c25680b71d690c0679784bb068a353c545406b80d6111c82840bd8d722032035c25f00a2031c03580bd0556111c7c98f27006a120c8378ead0e86004c3bb9151147e30140df8877063e09dc1ae86450d721a8418086a70bc9111e1da80c68423002c4418716817b031c1da904280d73e6c838904d010e084c05e8e1d0d861f9401084950c8a1eba028c0c700a2084403543478c8625da108c45f0776035a035c05104be031c035832520a101ae0638347088e01ac151806317620842151c0d70c7a41ba108c717018e2f54018821101ad01ae0188211242d0146063805100d600c492a800b20b6164422f876322ee112c6bc82a280d7014403580c700624954245c00b06a1112e3168625091501ae02880c704be4134155803124aa002c3b191771c3a3ad427887750c860d7458e889480a3031c12f805100d64142223c3252085014612f80c700a201ac8374051818e097c223874300621d8c8bb844b00a213fa225c4a7099a3e4c8218e1505562a1469c4447a0e201ae266805180a201aa12fc0c704be112a0bcc2ad02f1097e22380c7092e097c414905a84bf031c22f80d7006e19445b291bf12e60cd440382f307ae0a7c33186450d72097c46e825a892f031c0a0c03724aa03cc19a81c702820bca23fc51d0729111e223844b018d11a635c87ce8897194419a88071b6e28640528300888f031c0d28b2920e2414483780d7242e1d0c213c639053e201a0d2c76301e5031e029905f018e109c82e81a510023fa42c986791e4a12ec1748d4711c21e120d2c05320be109c82e80c7088e4104827844b1fd2164c7c881a51c26014c7f4853f20bd112e82e82ab0d7a49941c1831f08963c9425d91510a8a06d43c2857f0a4d112e35e876304a309440df444784ca031a014c2510f0a00a42e6442780a6031c01d9041068719dc162c6bd2405031e029905f20ce024c06382c51fd214fc2c88f911a0e340c1288c6d14ee12ac25c85210a46147c3258860826f0da44f887f50f8a46340bb8341026e2f52162c59100a641047c88343209e02141628f250a160ba2162c0531f2241041a1904f010a117c16243438b22069470987631e4a0c0e11f9064834b1b0c54286b9109a2c4c83140c780a6024c820905f20ce417406381a51fd21654181867b1e4a0ac47c883d90f0a3aac8328b8d22a21de48e28743044e0c7c43c835d06021a843b286a70da50c0e181905e85970b9416591ef014a499a0d2c053018e3c94049904120ba419c832808704260ac47c88e13150a109a063c09300a64174820906720be3e440d28fe90b2a0c0c33d80c71d560814709880f238a46241ae8b13254a1d92181d0670b2a413c31e9064834b014c82e80bb00a6024c82e90671f2241943a180532082413c15580631d5601ac9a884a71701024e029905f20ce024c82e8591034a3c9405382e984a24af20d2d05f20ce41740d2817f209d0af615e83430c8a06e20d2c0a70b223e440798fe906d200bc8bb8eab07a64192049c0530606029c02980931e4a384c17481a50bfe18143d541a580a6384c049808920be06947c84303a0ce417c82783031e4a0ab42238029003a15847f483690b2a475c83244479e4a0ab4128877909863fa40439065084f21e49948b9c8607413c181905f1f2200bc833917720ca3aac0798fe906d216541e9441fa46e1062203c4ad1e5e235483843f1806219ec26688590d764c8a1e9d19123f230621dac0350421079675681e5032b129c92583a30376063c30085b6831f02140c7819486c3194401b8407099611241e983610b4a0f1c225854b07690f4e20f854b092d0e4601b86511e5e41c470e87e5080a101c75a829f094e066a1b6c67b18cd0d1e1929070834b06941b68eaa834b00840d2834709b50db60298f2505d215fc33d84e52312143c28e83af09b633b2174c3610e9611f424a84a71d562534174819a86ab3e3c0078e1086a3239411643459e5e387425d82ad0eee1da40cd8a8b0fea46cc75a847d169203740108d8c84df17742db42519f22003c709421d804212545f742118aba2cda0ebc55d16bd02f682d8f2f1c3a3ad41569329033502c63ed84d680a7))))) (q (q (q (ReplayFast.packedGroup 6 0x19c82f80ed06620cac324807321e103b6017864f07ae1ae417a4093a2c63b5a033c0570082019c82790bb0126035c16e90c50b22430c7d690bf0e86192486091630d723b1c0cc83d306ba4d2c1848319066206c43a78a688127413c0178649018e4302033c0570082024c01780ed00ce035c02f836902a23efc7e191d7053e0cd4075415180ba0cd41b4815702a2458c76c4157a2c63b720a8c02f0a1a475a076c0410126013632487d521f90106026804120a6038e32487d521a5010602b81a5009a035c02080e3014e03b42cb8151222a395425a801118d905462cb80f3023f3f4402e91631dd503ce25a816481db445c7eb84b5002e2fa45458be50a7211f421e824508224b4c11840e3a20a3f1c00b80b78eee1fd48b185f704fa3b82026c0a700ae069402680d7008202dc0718e3921b600441e140e38b26150c62184b502d63eca05bd0cd219e049c1868842809b015c0d28041014e02dc06b80cf0412038c02686490faa397a026c5930022351c3b4925f083a1e2c02640e38b26150c621888b096a211c3e0913b114a192407183690e5630842fb871502ee1d1413d82790baa0aca071c16b1fb902de093830d016e44447e6859500ba458c77340b79086393c7e786130faa443a039c0b700e5031e05b80c681bb072c2db819280cf01fc01780f3066a019c92a405d84fa1fe202bc057040a458c3278083005e19cc1d886fd092616ec02e85db0bae219c0f084110cc60882063c64f241a031c218409381264182063c331065601ca02bc08325060cd40e3805701e502de327824080e711bc45c406f8af219aa032c5330821017602885bb0106189c2678d9e80a3188c316855502ad00a6037805101a200a402e806d11ae19e418f807b1e4a1e148a8833520810176037805101a200a408f8fe90d7e413c02e9041055600ec82e80651e4a49640a482830df6179c25d8a8702c21ddc06e9171012e05b40b88785021215fc23e8a21164a0e7c90d933a805301bc02880d11f22419c0398f250052031c82080e31fd202dc2cb8302816f0344037905d016e1a3c755859d0239038e02880d100de01cc79280c720820ac401486bf01da1a1c82e831f097645ec0da87e30376455c13f858e818f00a402880d100de01cc7929067018e3fa492c80e320ba165c174917103f220dc3c2877881c71afc3b2842106c5031e0148051048e225a014c05101a201bc0398f251f221afc82780292082052439d86fb05a2179c43c80c7157a171c75540c781a201bc79282ad20ce417414184bb22e21a942bf8bc901c500a602880d100de01cc792904f20ce4194276905d0052031c3e68fe8818f167c44b407380ca020407a8072816f034403786bf20ba1d94347906506ba15fc1e9407380ca0144068806f20ce3e4470980731fd24194068806f016e417454288ab06420d74938838d0692090a05bc6bf01a201bc3b2868f06ba15fc8e283991d5501ce1d2805080cb0144068806f0d7e413c02e904100ca44fc3c281be80cb014435f80d100de094202ec21900a3031c02880bf00ca01748229077088e41a40399217016e3ca411f9074816f01440408065088e41a40398fed20ee3e5406380f51c2e2a1441b858280e70194223906920ee01748228f95018e02dc0398f2909760ac43bb88770f3501ce0288247010a0dfc06384470aa5017602880c70ca22ef403280c700a216fc7948f9520ee01748348151242e06540398e16832b003c95e41518b7e3ca425d80b7010a41d43bb8877173a0a7c33a840080bb031c02885bf03ca0172032c0c700a202fc1258065088e035c90b821102a2031c0f9820904be0fa40ca424b80ca111c06b921700a2031c8388f9304963854227801d11c2105c756851d1a321392125c00f150a497c42685390682147412542118422019422f80d7018e07cc108845f00ca054490b8051018e0a8c00587470e2e00dc2e942a388be035c46088d51e4106568b6858280a3031c0e0805080bb00d416a80890cf6194420284d5066a0d3426582f300ba0652108c15100a2031c22390430ca2201c19a82bb056a055448b4195806a101419a834d1b660d5c1e8415180ca031c02883f101ae0eec1f89217010241c47c980d70062018c28587171d5a41bc70a8199150a213445584e524be0d0458992450f8614e428e906d0e4e05d435c86dd0376285c0a840ed86fe479c165839280cb01441238065018e03b402483b5032a0844123804904be08d62c88c6d046a497a0cac0c700a203b401a80c700a20ed412380491c2a3c9c2418ead032a1dfa12fcf2f095a41c43bb84bb05621f8c43b86a3041a1a9c11392ac848f1904321858a81db00c48bb808506fe16e40e392890c8a06341d3836e818b19444bb406580a2031c032904d018a3c841da90430b2212ec5d2851d16a60d12062d04d00620db492a848b20850196028808506fe031c01b8065057a120c38b80c5048e03b20f2c08506fe0cd440382f3026f0aec40440ed80a2031c01b82bd01da021403284831e4e079470a40ed86c2031a062c08500ca00dc24187171e5e387475a83910976114a035cb6d17390146028905320ee01ac7f68369018a3ca461587ef0fe621bc4539075055a1d0c2a687130d4221ac83440c580a201ac7f6905320ee031c0629045055627c43fa915708ea2ec48348d4f1789) (ReplayFast.packedGroup 6 0x95e068879c818300cc06041a5834a0fe2047c635011d06be31781ae82df1cf40b742518ce249ea049c093104908c638e8796844b02dc3c240ab8c5e02aa012c0250d09088e020904483e714b41f2403383ce00ca020c04101a505b62d184c4822f045c07580ec822f014c08b81c102d9075e542884d1625072e2c886d882db031c0b680e30b22193444a81b6826f19d409b41b78b22212c5f7416d82da0ed4071417190020e041b84147803a050a09bc02100f612943cf82910832206c34985e307421cfa092c263001609ea086c4b70d7e06da075c0d101c7014c08b40d38066014c0eb81168067086401940a98d7e028e06888030ce60b84249800508321a340548456809b19ec14a4033809a00cc05381570eb60044005826501a6038c05180eb1c9a098c73140eb8a86095c72487a31c9d038e2b382b902e1034e00880150016072c06985150f7e0cf46e840d38022005428a8dc8814738d471c84e91c6100ce05380d3009a03ac051813704ca038c09284bf055a043472a911d22062da401980d709063bbc09ec10b04a1043632487d5055a12fc88d910116d20fdc01980d704fa120c77640a381d6034c0268343014604347a241378c921f547b3410d8a2a19cc1e28f6b083607fc0868f188147034c075804d0686028c092c6490faa444a051c6730836038c19e80a309ed0436327920d04bd03ae069804d08360494075810d028e1fec7b58f5b1eca12d420d828301ae0b749a2822481d7051c20d8675024a099406b864900660cd4327920d01d6446c889911922020a7c2cb863e824b19d4044883d0461034e0538137009a07cc15d80d30c921f547b940d388360a0c164864f01a612dc27380d70c9200cc19a87d5090603ac111813d1cbe3be43fe812504fa042c14e893481a71f5406942c98c921f5486f42bb8576099432482c905961f547b642cb91f21f547ba42c98faa3d7a15dc2bb0a861de493e8b6f07da016c45888230a3a0084724843d08221dcc16542bb8a8649f402d90c883e704dc026841b0c9e2f0c0f942218ed244f43949189092619cc0ad8005057507ce3398493241a13dc0028007082a106436586630d66088c1108331059104de026864f039607cc16c8f6f1ec212d46a38033066a035c075822306fe021409b42d98c9e192416c84e701ae051e0429243028d0b66471910c83e701340e5864f177a07cc32488e31ebe3dd447c8f6c83e701340e586490a86193c93e88e300b6441a0e5c64f177a106c0f9404d809a072c0088017014e37b20e5c037066e013602681d70c921f547aa40af816a035a026c26503ae02bc174804d21ea43bc87290bd03960ab45b480d721e60fdc1c5827d10ee21e416c8ed6809b075c13280af009a192417987d521ed0bce69887d521d10ba60eb864f05d2192447190f085d302bc0eb82650c9e192417488e321ed0ba632782e904aa193c69890e90d524832174c8e321f902be0eb82e90c9e192417980af21ed0bce32782f3055a1cc428a80af1db50bce22f86a9241a4302174c64f03ae09940f9c0890cf6483427b41d783ae07ca16cc16122ae46fc3fb41f38faa07ca131c4b704c50b562b88eb484af12dc2a1825715190aee24c8419087a147415d42cb9dc621fc77342c19e1223e478642bda3d6185a15dc77917ca21341ad42b9802200540b28dd109d2374a15ac0870f7d0ace411884d05a5094613e8250854712d428c427f896e0bfa032c45900c909ee25b8c7084f312fc25b910684bf021c27b4251897e0ab42758b488497205c04483e281b343fc06c9116848b0fb488640d9896e2c0a04ec57f00021e4c3b491b30216066c06c8461037602740cb819084831de442688370b36494a118c4f70112193c32386fd19da136c1d7845501521b4433341718ace05c2108c0210c3507e60108079194e12942d9845926b210620f9c0370ca224520f2c0291f2d072e5b58f50836b165c02e41b1802237e20d2c015002e3a1a0cac1c70319064e2f787a482e300540088dcc82db00a4835404184ca01020b2c0150022373a0abc017002237c20a0c0150d2d04ce099904e823f19c435a803f0e6a196c238411780524182076c02920e5031e014907c818b17ac23340b7802a005c7424093802a005c7454067802a005c74840578c020bda020c17f005e01043288057165210ac0338f951fae3ec47e88fd51f8e024c06b82dd016d024e0178649018e3f4a033c04100ae019c8298651100e0cd416082b902aa045a033c0411652015c033911720e643fc0a080d70b2e047a033c0411652015c014814101ae0b7400b802f0ca210ac03380930b2e017405b91631ddd02de2cb83690e8605948eb84a70d360a7c6ae8bf70cc622da049c651100e0cd416082b902aa368a033cb29016e441202bc041005e2ca403380d700ae024c2c28fae812700bc2c28fcd1f923f3c3a18595084d015e0208b2900ce035c017865100ae024c06280ec82a3192486c40c5805e164c00b80c481db19243e890ca8127005c06b802f0ca2489c04983690b2a1944403833505820a7c15c815518421fcc32488a7221a306488340938ca2201c19a82c105720554039c649221d019e0a0804080af01040148f9720fa19440178b29109241ac70c8591001e25da020c0570082019c82f90f5217a3ef403980d700be017404940738082)) (q (ReplayFast.packedGroup 6 0x14c426085490bfe0f1c047881281230244021803b0d7e07cc041867309260cbc0d584a30c8e1954049c5290821024602180910142007489f82d50086035c35f82550e060c7c14c80930c92178428e81ef1fb23f2c7f08fc101e63f7a049c043028208940d2806711b6024a0f7c3270c6244ec0f681ef0bee0d8a050c04301420b5603a80e28143010c04886bf04aa1c0c18f80a107fe0a62048c0630121028605082d5053102463b1807f0d7e024216ac6bf0c9206fc72c4091805a03fc0e380570b42145c28980908533010c07140a18086038c00880170141019e03382d4850b12d423d882f106644f48c4842315e21df2127c0890605067e43b839a8173004c6c3402788ba093c0cf87c9004e02e45ba40ad833e1f2401380ac84d7003c0098dca81d32334074424d862609aa124c38306fa4a22021c04302571af4011823b06fa04ac16c423b86261c3c182412b86f60ccc90940698b261eca021c06906361ae40218249051a4ccc96d934b049a1bfa034c043241608ec1428043051a19d40d4846300464704459812b0302105c312856b00d108ee0218201851a12443458313049a08020d4c37f23b9058e1bf8687256a0f2a095c3c102cd03a600f80e9047606a414c867322ba058c09540438cda010a173cded001a3a1214ece6717aa39d202cc41f0829010e02183b5050a010c02c82638ce6008c24987590ade1064239885f129d01661a6804280ab1654093404380460f7402a8059050a010c0ae90ba80b3097c02c80550086098c3c38e2e84c73eb4862838b2181016602a82850086057485e405580460f74142826300461ef402a80590086008c71e90e91f76003c14281d700be24443738f4e80ab0a141318054813b1f043e1884710660ba202ac0590086008c3de80551bda02741678e84813b008c00680b51efe244478182f31f7d01561678023053a391476f90fd001e075c3bb80550fea24447ac82a915a2027214ec0230272372c721801306721b9c42383450f8210e2012c02b089e2d4c0c08473004a15ac26c843482bb1934011890702b9097e0118285120e19340aec44d07b62fbc0c08473232e36c202cc2cf050a097c3c38043050a008c02c87bd1f790166021828502ba008c3de8ed7053a3d44488901700b21fc48e2429d850a3b5c01182f321dd057601182850f7a38fa021c2cf008504e60078a85119220dc3eb404380460f7402181391f5e3b2414290c72196218c86641398f0e0a140218023053a04e417382ff1efa05746f542ff80260fb43949189072202d480742e79d2e37240aec321016904e671990d31f623b2c6ad90d706b6402c0cc84e50b2e2a143d887c30a322c248e28837027205d425984a906ce2f140ae84810b5d0a76021802302d20a7417f8fb905ce3c042fe8fb685ff0a74021802306224384767812505fd0c46021829d0622004c431872923120ce4871431180463b4c09289111cd90a76142804300460d6c32990d080871e1c021410f86863bb2021c285021e0a740218127071a0c447e78def0b2a00343f68fcc8623008c1aa83ed068e4442021c10f00460c446f7891100850d56009838086230a74087802306220916772801304890c4601183110026218c37389111ec10c466e686131dcd0a76087828504bf3f1c770802321fe2af43a0410f80460a741aa825f06220e640878f848733008c00983ed0e5246241c8810f20710e46221833920790c4612f835500460a7414283111fa10d0e81683ef22350c461428023053a004c20d83270f820d0c21c902a84bf008c1aa825f07220bfc4888dd506223c3217fc01307da1ca48c482ff12223dca17fc16906720bfa1c8c28500460a7412f8f65004624421aac023053a0a141aa8eeb021e3a841c88e7c821f02d408785430ea90e466e1838b1d490d56011828504be0d541cc8391122239921ccc9111ced0e461c889111cf50e462c881d7122236fa12fc02304bd0e367708ee91dca3734743859503ad0e2e2c881d686df0c5c1b743858b2e0da48c943758ce2008c0228313062e1afc2f085290eb20dd416c4381801e37321b2c0230ce61b2c24c86550c8d0d8e41f8efa850b008c0228313062e1afc2f085290a5a1d6416c83c702f60a141999270850b0bec2a7933084930a141249332843712d4408912680db235c1c0806d0c060014332821b24090d861ae85ce827f139445887b10a7204ee0cc8d630c5214742bf813f0f8e471209cc13b0d9e04e21adcfb100263b2a1abc76302fa3d521aac9111ce50d360438302868f0da442843459c0224446ee4343804643d488b829d22090d062b78493119e106429b84730c5e48d426d88a280870d047e48e871e0a0aac3a084bf00850d0614e825f1e110cf604183028673164458943378976066a19ac023120d0cae2498bee8643003c0068e82860719cc24983fc85ff40f44888f7685cf24447be41c98a9e07240a9426d86ee1aba101c28504060b9c13640e985fe10bc8a780e904750c0615492ea85ff453c11d923312f90bde0e3802d029d0bd615584b505010bce08582a90e8212ec40c42e993fa0e143be42e1855646b212fc143237246fc12f922a85b30a4c38d42cb81024552164c4451dc90aee25a82a4857308ac222429d8e8212d48e4915712010a462a1810e84c7093c47f425f956a2ada0c9c0210325) (q (ReplayFast.packedGroup 6 0x2447b640ef8ab223ec73a40c7818208ac32480750062031c08a864d045a1dfc07785390c0e13340628fd9220e44842c8816a818f00c402187170c9a08b43bf80ef0c0e031447d8ef28183010c38b80c10ab223ec6f140c18c92010c38b807500621934116877f01de181c06080c5889a193490684710822230c33e8451078d0306018877f099a392c1a88e608173014405b80b90aee014205cc84901720ed4068816500ea030411581ed1cae39447238de107ee3952060c0d105c2053205cc0310c92034405c8227045607b49568e5122fe1dfc35387ef094e137a05cc03100ea02e408a80c081871dec22685351185030615580d11de21dfc9a784a711a63bba05cc0d102ca3bac88980918d72024205bc043022d028602180c680a302840218051022e04340218117016e3d4c15588270e6239ba05bc0b7021e010c08b80b90c8a1ae41ec8649018502e605c84930f920314021811711f6030404840c5904e39cc73c830f053902e602181170c22314c3ad40b78d7e010c08b8075014502860218051022e028406280b9016e04e47dd40b78086045c05c80b70042010c08b816f1f7a07c425282ef016a10646f68f7f045601e40fc91450d7209dc16886db0fb905be02181170273005c2ac40b7816e156205ccf4f1ea202e473780211e06010c08b80751eb204e40e58ddc81733c0c021811700ea3d6400b8f4f039602e2062c043022e031435f86fb03e21dda062c0c51cde08447aa804302b7192408b40c58086045c03a8f591e063d3c0da80d70c920d5c6ee822b022a3d4a050c0510142010c08b80c5021a043e021811700ea3c3c00b88fb1ee103160218117018a04360f88558818b031408686b90042010c08b86491ece0cec7b9410d821a3c1c1608f04821b03140108043022e005c08681bf0ef220dc7ae87d7119104360468043022e09541048f5b194e0bbc21e8de11eca052414182e10456077425a858d15aa198c59e40c58086045c3088649018a1ae47b98f67042e3d7a062c043022e03147838f051cca164413e82f51e11031602181170c2203140df8f5c818b010c08b8611018a164463888c9037e1de4193925f0be612a428e85210a3e20dc3ca81df08fa106400e8e7504fa4b5c39881a701220a9c150835f045608a460986ea818b010c08b8e73078a3d9408a81ad045611f43e48de08143010c08b80c50142084435f873b104619246538279179d02861088043022e1924050801711f63db2062c043022e01d4062810f021a3ba43248761221e05f4727410f8086045c03a8f631ee217c43248f74818b1afc0218117018a043439d88790c92043c16b817d0a721e0c77187611c91043e1548279220e2e7488640c58086045c32480c505ae1f2c0be85ff0afe043c0ad85f1111204520adc5310086045c784805d01ae13042a483c702831274409410f9ce217c473a40c58086045c061ce7706021cc2050cfcb021a3c2a047c0c3032e05dc27987c304ee20cc06240578086035a028c08f0532018c028820500ae028408780430e2e02e2087c04300ea095476e8dcb1dbe08ac3248edb0d721e3c3398493065e191c208874d1db2197432a82ab0e8615b456d40a1840a010c38b808300ea043c0a080a1055604541158df71bf2150c9948be2814309f404180751fba07fc7c2864909260cbc1d885a501423f620a0c10f040a010c38b808308d9043e1028083021e0aac3c08dd3045608343f191c9231a056a087c7811de9015e10280430e2e015c1c4810f0d720efa087c0430e2e0e24728822b012102863c783e70945015e04180751dde3bc46e7822b19da129c77582ab11a64d3a028c075019e014402b87630142017c0878fbb0a7e3dfa087c0750086043c06b805d0a7e43b2087c0391daa14fc42e40a1803a0284087801507da04b67e6853f1f11043e7438e8f052239f2050c0750086005c3bc82b3014209f406b81ff016a4442050cee7016a3a8a02bc05700861c5c05080b991f6192405c86b921ed02e6048822b1c810286021871711f63b6202bc0430e2e014403a8057014209f408781410c8602e409681ff25461fb20a0c54300861c5c05c807524be024402a887c821f1c5c7f181ff020f013c06b40a180ea3a1c7478e9111f23a2a02bc05100861c5c03a8779109a015c32186b90c92028413e80b9025a07fc887842d224502e603a804e81433b9477c81871df5015e021871700a200043c98779112221344118075037e015c13e873101224b5c153820b0456013c05085431a52227c92f8be90dea138c2e1851f0bda015445f40a19cc639341f78e0a80af010c38b804f1dea150c92f8ef700ab164402a405180ea01443b1805721ca3ef476b90f5036a405a02bc07504aa082402b8fd71f8e3e0c2cb836911b1015e03a8043021e050413e80d704a602e2028c0510d72041c3378075009e015c11580a100ea043c04881419dc23bc474e80f31dd5043e88e91031dde0fbc81740579b9e391c6f88e5707de3812028c075009e19247e9810f2201013e01681c700a2013c02b85b6819b1e3c67680cd0821041e0218225037e43ba050cfd1022a3a22048c1a7159e18c2047c0910532200c03a825505ae1f2c2ff85f50b8214c40be86b7011e16f406d862d02de323453385db039e1b740b3865f162a0e1c1d992710d2a052c1728106811f) (ReplayFast.packedGroup 6 0x4ec29c9127215d05ce0f99049002a056c06e90a90b2605cc0ad80dd215200d42c241ef803a07bc191803e83e7056c0f9825f212d07ce0118fa703e61afc02285e106160c5c28e81bd1d82058c41f900082c7008c042837f046e080c0b141f39f4e42a4100803f03de004c0078ec111c238a20f7c15b01ba12dc6a3827b2002200485b415b82b642a40448ced07620ed4253857f216a46ac84b4173a12e1fb485a415b85be3b04044867b0cd217144058fa706c2400208fc541015302a4049c673092607cc0b9832f078e116404941198c92088a06ec0dd00ee410a06ec11901ba047a03bc1ef00ee056a0f7c1ef212101de167807682b719b40ad41ef81a219b40ae415ba1423e8484e87871c46184c85140dd842a085c06e411fa10e08540f78eba81bb085475d825504fa089c3fa825d04b60d74131815b093a128408f90a506d2049c03f934b063213f406e887a84c70d7410a825502b6098c8528369024e0a369a583192511098e12886b1023d094e08f8b050e6a12743824227842a3aec113915f1c450856108909d071e1474653843d0aee08548484227844e0bbc75d90870f0e410c32481ef2141089e17782270f0e410a113c8492122085c84e801d1d7600543bc8823109a0b4c8514217823203448488ebb0a621dac7d090a5267615fc02e8127213e14c46b18539002a09543988be9053e1edc25384d680ef3e8435f8ebb004617bc2f080450476147429691cb0eb20c2c18b82d9107e0f1c09385ab06f201da10ac569214507be35c870b024e3e840098215213a03443b5909103de036a10acfa10d721c2c093801311c6141c0b890a5042a193484842159086428a0e6c70b024d0646163909482b71edc84f413f827e424425d9094827f12fc25b909e810f014c820407d851a19d46614077839a064201fc22700ee04fc79b807d1e7e19c401f8f3d0f1a147479980e125dd01f603e8eff0522376400780771e6a04fc79b8f33042e3cf203ec253044d01de09f807d00ee021c0d7864902b6045c2358262810f021c3368116810f14547358eff002619cc09f8f3700fa3cfc03b8f130b2a01747988397042a3cca03bc13f1e6e021c03b8f330ce6176410ac2151e7901de043815b00ee06ba03ecf3d027e3cdc149807d1cd600141488dd9001a0fb42358f3285270c0c14985751cd50a4e09f8f370d7a045c79e8677002a203410a8f32852321243e4849305223cd2113c227035d0a46799813f1e6e3cf479c8b390f92147423e889f23f6364a129ceff0d721f3c79a81c11e7e19b408b80170c9a04fc3c88f36844f094c6ec8649044d094e09f8f371dfe3cf412986131e65094e23582531e6a056e181815a84a71b043268257089a00e422f8035102a062426c422587661b7c0aa4185844a061409f8043022e19240d782530522237c123880301b50a460c2813f0086045c32481af04a60a3c32c88e2851f1afc29882d70f96115436e80ab07c1061635f80d301e2061413cc64f047a480c037867f184e0cc4149418581a6094c21d818484a7094c09f80d101223d047a382d70f96200c29c857f22a63d0a129c7e101a506be12982791eaa045c7858017035e0a3c00e86531ed90a3e08b80d31e763c2c00b81af04f23d543bc883700ea3dd46f287511eda0c040f18f491e3a19d40f64279835e045c0698f3b1e16005c03a8f7501a219343c88f66835f3d7c0d78f67044a02a20d7c1af1eea082c33b82c51e7509b61818007026906be0d782538086008c2478f3a835f1c1c28381af1e9208a633d8089076a124c67681ab09f204720d7c041045101660d780588453024479d413f8d7e08a408b813f044a200c01183650bc108a609f864910063cea09fc6bf027e3c4c38582291e7608940af81490c92045c1b78023049a0b641bc817b06660f52114cf3501a23ccc3e582d70afe14e48a98f38827f08a477f816901a23ccc11285f50b82036c10886ad087a04fc7354229844a3cfc79a859701a23cec32481170f0e0b3c6ec8e6b01c21462113c787022d089604a820b044a3cec79c80d11e6614c42f883291e6908963248375022d082e0218075022d07ee078820b03f609b2105c1fb0cca4684204414d829a42120fcc843221907c676f80d11de107be21e813e8127124c04941ed810a06e41bf81a924861e7c14383ce83bb0774345828f08820e4a0eed337067e18ea0dfc0810d1609d415f830682ff05fc069403b808600ea080c07f020106c6020903e835b469c8cc4187835a2124326818711c6024471d4187814206b442481b108d601dc32681bf012208ac0c380d10086238c86e90d7150a18c42078035131e073c5b2831f1e9a059c3b680d6837f238c04890ce80ef112403b41b1835a193447180911f7106b642480a1030e06b41da910f089a034488d864d112610a440a41ad8c9202820d2c6491cc1061e00b8075036105de031804e82df007471241658122435a0a6c043209e01d48624139802e3eaa08ec479246211da08dca3908f104560738566821f428469890b681df45b404b40c9811233b437e854110060b6c1fa40c783ce030600b871e817320c45d6849b12fa453c2ed80c9023a046c416408f8c92425a03bc6fd08e20e5200cc11b003201dc2cb8369011d02460288577017202dc028884900861c5c32480c10456031c07781150c56)))) (q (q (ReplayFast.packedGroup 6 0x22056d0b303e6426c07d810f03de3384856900501ba02b42bb8e2d1d8a1d5c28c88d5094e240c01f41f383de42b407d9005021e037485c89e1216507be05681ef0eae034484d810f01ba1de441b805100321924826823308fa364c85941ef80a204da087c10f023e42b2087c67b011203ec28381ef021e07d20f7d19b092a25c408d410f815a38b40448ec50eae0b8a056c10f003a051401f884921361f2423e81f7106e3eac3bc8013002e3b14056904c822b14fc80240fb810a07bc85681f301ba03ec84d90b9022a03d43e4803f08fa0aba08ac1ef215a42e408a80fb21361d5c012904d0c9200640f6c675052903ee33a80fa8353129c06a40fb822a1934042924306fe06e40d4920d06b21a245f7800310f607b407d877e83e707cc0fac3b5213507ce0f790ad010a07c63c090b883df014400c827103c71924826411585de04520e3c04120810326068805101923ed20e2c0511c6d06c6167810283471e1c6fe417da0be010c84940e781ce032a0bdc675017905e64e8813682e70a5402c41678b2e0f4a0aec2cf2082329c252815d029e01620aed09b02ce057416790410022424c41380dd071e14744644167859e056c820415d85de38820adc05100b1054e02c9040821300640de81018c92410207cc22301a2410206ac0310c6e10dc28180f8813f129c04f825b0212035414f8101007d040e0818722829f19c491d865504a1052e13582e6828f24dc93283490ce20bf439a8737063a008c19982d88283010c18e413181a23e7c0288131003104d63ac83c682631afc20d864901c6008c3c3824d008a1d642f785e125a60c5c29682d9078e0ccc0bd854f02a5040e00780131b8d036e017813480a314c46b1854900a102ae06e80912175014609883150a624cec0be80510e0e1adc2e08167162a0f340559271029e040c34592be815704c42988d63267617fc02887071006084418c92850c36002c29c88af0bea0c7c17d814b031a036c2de843d08160a3c32f865901561bdc06b80d111be1a5413b88b10ef20c9c448913b0de617dc86141318a624cec6b186b70dc61b840558141038901463ea80510262200c06e413180a21dac068909b0be242ca033c017002237a2028c0d100860b5402182090d6e14c4068850700a23f148338803012205340be933b042239142bf81f10456028418f8066814349c4343835d238a035a033c04320ce005c31840518d6e14c46b182110a72019c4118425087a104423e8c8d1006084403388370a624cec2bf80d100a2028423390ce814314c46b1933b0bfe16f435b870a80cf05f40508067100639742f88e4e80cf02448dc87d90086019c115820d041e0a7c18f931f061607d413b81311006433c2f890dc826317d422d412184ee19d40d441138082088c0d38ebc8163192404340798a0e02c40d8801500f2044c06e407988d201e400c40b180e2193428380dd02ba008c0db8b05211d01e63248071207d01663248018804b008c1f64019a15e02c484b805901ba006410e8ec0803302c484b805901ba0094846801920920dcc192803e80b3006482481211c520044058909700b201e485488d5077600fa058c019209202c40088e29024301e485480590a7e043e08787c88163016403c90a90786088406e40a983c645642fb40798032412403c8ec1002a034484b8025023e037425a908d00b23e9c0da890f216d01e606890970032412408f80dd096a00841778e290022157a02cd001024200648248025211a02c401f82ad02b6425c02c80dd00f23b0409e81311c5246fc0a34079807e425c25f8025211a01e415e881d034501660ad9097004a4234058803f0032412405482131c5204f47608021092a01620adc0b1007e42dc012908d01a242a485a8179076a0372058d0b7005a4954005815b212e034485480b106a20372058c0630ec6112426680b082b701fc85a80630ec603fc06e80a90f0242a207fc41b038e00b422f804f0d7e23ac07f85130a2d048680080190d7a0e0c49b9265256a048209dc2ad066d01c6011832a8033006403881c1212d043e24980dc80e301c43c38e2880e3008c03890a91f4e003c1f690b480e3008c00c854101ba3e9c25a8070803342dc087803f027642a40689097023e008c06e84b5003238a40388fa680330094846811f01ba034484b87632002078c1b4859710661f0c7d3919100323b0209dd0b50276037485b810f007e23e419a90968277043c19e803e821f043c854813b0152037209dc0d1212e12fc0118fa70abe003c0098e29015a3b02087c0cf216e009484680230f0e38a409d810f180a0da415a90008277003c7d34025804a400440090b70276425c06890a9048e07cc824815b01ba01243c880111c5104ee0129001074a106c0129001100242dc0ad80dd215216d485a85fd02ee00fa012c0250276425a012c1f320920094714801102e642a40ad80dd14a642d209dc1f320920094714801102e642a40ad80dd02763b04010889b030311f45f7402582e642a409d8ec1004207cc824815b1f4e005c0f79097089e060431a802482e704ec760807b02b603740f9904901a2235c84b90b702e638a489f803f096e355400b8fa682e7056c06e813b1d8201ec46b90b701a2425c0f9904900220f24857413b9f4e05cc068909703e6412400a815b01ba13943bc87b11046) (q (ReplayFast.packedGroup 6 0x19242c8845f1fbe1ae433a870b101a032c0968fc31d1e0a8c6fb408d8012117c03a80431fc6061c7e284b51886035c32481ed1fc1021e004804303ca021c7df864d00ea117c00d844d006a224c40a858504d2035c00f930311c6095a043cfdb0012010c0f280751fba117c00d841b0bfa3c2404080f51be60044529806d82ee035a015c597047d006e004804303ca01441dc86bf00a2034400d800b04aa00ac7e080c900fa3f2a015c009008619240f2401b80a20024068804303ca006c0a287c908fa092c03a86491fc23f047e581af1fbe07dc5b3839a8037006c02880d10012010c0f286491bea3f04746822b088a0c8c0d7401b80a2002402181e500ea04da009c08101e9002600481fb02fe002600d80e901ba00ac0628591001202140094009807e03a406e801b0056031409280088057004c00d8009083603a406e867903422744400803f0636035c27380c1010d006e009806d01d205c4036801b0446004c7d180170d72002407480dd0e16429c6708864803719b4009c019002601b408c801300da006c1388ffc803705a4036801301d2002485381bd1d7a008c06e84b5083619d410387590f0e020434c8e25007e0a0c095810b19c20b744ba40138012106c02c8087040203a4004841b01c200fc06e8013245e20cc8c4877d0a3a100c27340138012004c20d8059010e068c04b8f7a8027016413880090836021a004c08d001200c40158013022e159c0478013022e016433a80090006006c00980e901ba0a54057408f802200546e34009803603a4009800901ae03742c2808c810b19d435c81bf07d60fec1f992b5062a0554112835d069e1c9c370851d23b501ee0a380c480130234042800901d2037400d8801018a164412388848037004c046806d0446006c33a807b02e63ff203dc06d0cea42ac1348ebd01d203740b4807b007e020433c90a7018a338416e8fa315661d0c0b3819914d20d740e9874e80f705a403682691d7a005407480dd022200141db8ce1257a429a00dc01b08fa02340018bee8037023401a808d017e004c036822304d23af4046801b007e01ec4248e2480f7005407480dd00da25341938121234a3384233401b818a004c036822304d23af400a801b0119007e1bf824701aa13740c084d104dd006e07480dd00da0c9c0ce91a51ffa119412381a880270234424808d002601b47d1808d037a008c00980e901ba040c04780b51ef5004e07480dd003e008c009828b036e0312009c01f00460b2c01f801304e2025a009c0e900460b2c424803f01ba01ec00d801301de389a00dc01b1b8d025e07480dd001e1de441b807b012e226c7ff401f80da007c75e801301d203748538023059600fc3bc8837012e01ee23e81d8803f01ec00f80fa811f008c04280fa811b03a406e806d2126023c7fc85931f3e057475c80130cea02348e2835d016a001435c934b04e609d418492b50dad023e33a8295011b006404680e901ba01b4849801902123ae47fc85931f3e023c3d9812320810236138810080db03440368051011a042475c408d811a01b406886bf01ca008c02285e11f3e0c2c18b851d02c620fc7fc40e580a2006403685070c9203e2058c1cf037d01b6036819680fb12d4636876f17d101b606880b10402482c03680e501d2037401f80230286040c3bc406d8d82008c036883b240a195c03e40e981d2043c08f824f044619240268018822b123435883ad2589043e0fd817e81d303a428381fb008103a612781170c920064283804d809a1ae404483b70cf60ed424983b1023618bc2eb8739023a4adc0df40c58136014400c81e30f0e028e06280dd0136034484d8139007e018c3ab805100321924087904c8137026c826802301461ef484d40a38136413406280dd0f0e42b40118115007e018c4888757016a401204dc0c501ba026c84d8115007e018c7628fab014600740a2908f04fa066a051d0ad018a037404d909b022a00fc0318e2d0386013c802409b9f56028c01f809b109238b2062c0c503ea047c0f890ac818b03147628fab002607d40028779023e42b415990b8818b314c71680c51f56026c031803e818b03a482640a380621dfc26484d1018a0162049c0930145038609f80e081cf020407340cb80f6032a0eac20b030d06560a38370831b0084196418180fe065203bc04300ed02b606982ec8137026c056908e8137033c0f7909b01360634762818103a907be0f7811501b907be00b83b52136056c11090ac832f014400c418d831a401404d8882831b034404d803f109238b4056844d17de07bc847847d01ba07541338ec4813700fc00580050006008400e80231d8a38b48268fab00021e4c08580ad0efe423c253827d034e0e8c04d835d0376065c0cc818d200907be7168011215a07bc01f81151a8e226c2be909a83df42b40e1c0110c3e20dc91784a71206426c52990b88337117c3b187c9200a338423e87992329045608a8139215a12dc6a08d450016008400e8d4718da49f41758ec51c5a16042c3853b0746066c21f8621077a070a08ac3ab027242b47d58013001e3b1471686d5022904e602880191f5612dc09c8ec50026192482680230abd04e625b80210272157a087c02301a21afc022824d0bc20c5c3c382d9021e4b540038b1482730b3c09c904c821f008c84d830301ba194c85940fb806a) (ReplayFast.packedGroup 6 0x1822016c01b0026002c030802d008238ac710801b0082037471388f913c2122404d402d8026002c03080db1c560374710802d115a01fc6fe89e11c4d004e00d800b00c2004c71280db0081004e3c3801b002644fc00480410446037484490931d7a429c3e484b508fa0a6c1ae864904a60062009c763227e1e1c00d80090082088c06b80dd21123af406281b51f45002e00d8061008602440058013217a38cc82990c7227e01d401e81650ec6035c1e490d08027002c030801b008a082c0098e510036010c70b81571cae38fc1e4806c808b006c04080f51c8d002e030808f008a002c04080f50086385432480af1c95002e030808f008a02141058081008619d405c800b00ae0a5402980f50349002e2a1859314a614444b7800b108a11f489e85a91a5102e633a8543035a10f42dc805714a607a44b7408580c2023c022808101ea023c030804501020edc0218e131c8a164432480851c8501160488045227e231c71740458122010c104803d008a1c1c03a814d1c2241443b18a5300ad01160488043008a38bc7088e3b1c62150c2c8816b1bd50116048803d0086082402280ab219e1d8c42180d6808b024401e8209008a072c0a640458122082452987630089023e048804300c2023c89f80f5000a020403f90cd01ae00f405a40a184164442047c0910086018471c8e4d0416398c2c88e1b0c92021472f407d86ba0c2c69640618036020c03e808f012203d403280610f0238ca047c2050106023c19e8e0f0c92006467684930ce60256026878f082248342ab80938caa1ce40f0408f8036023a03ec01b00fa0814715808f8142010203ec091040a019471c406180ca38ba028c77f26062cda022c0571fed00f60218230806700cc01f401b80a2086435f807d023e006c04880b9012a031406e8061004601142f0830b02621474294852d011e00f41c28fff20061e1c3ac84ed078e07440c2408f80fa1afc0308023008a17848e5823b0d7e008c2f0852d0a52011418b875905b20f1c3dd83790b561ed203ec2cf0176018600d809100321924075403d9d7e3b0c0798e9480371afc028806100fa02e400d803d01e209e2030c07d0d7e018400d8f9d207e0b3c01180451d6e1784185851d0a5a14a441f8ff7011e04d203ec6bf00a202e404a801b017a076c049864921b201f486540bd80c2029c0ad406180c20c7c02180b9003600f435f80950c9202fc0e2805121c2436405e809305de1f8c865823122f60f240c28763201d02fe02180b900360ffc01e40bda2ae472402180b9003600f432486bf012a4364049821b2195018602186bf012a006c98f839d017a014405f806106a606340e48192817f01440a040bd80861afc04a801b017a014403040bd808602e400d803d01fa02f405f8185018203240288150819302e4021801b046206ca060c043007a3b2486482b91c6102fe35f839d263e01440a0835305ed02f6028927106f21afc1ce852500864c7c18e83fb06a61d8c07b812904c102e602880b90086034400d8091026502ee8b180d28173086405d80b901a2426400d9085012a426c84a84ed007e02ec35f80230f0e17843ac85ef0a5a07441e340bb8a0e056c07c409581a20dd4071809500ea056a05cc11f00ed003e0078f9c8163087c4aa91ae8143008c941408d811a045a047c54f0b56146a00dc0510035022638580d6803702ec0c2808101ea02c400d80170d7e02e4004808900ea023c22f80430752018c06b807d1cb24484779822b0b2e08e405040bb8036023c35f80890162005c13f40b98c9202c2044c051011e02e4004804308be1afc05886750b16035c2cb864900ea034487d90f7026e08fc00d8edb030a059c0448242817302c4324800900ea034402890fc8163002402180ea811f019404780090086014c047800900ea19240588051003a3f2c8878145002e06143bb9107033e4432058c649001201d435f808f008601447e5910f1c9619d409b870b0456441c772910d02be035c222874303320614040824315660d2c508408f8012010c068824b20ba192402890e881130d7495a40878cea06fa032c009008600ec08b404d8926019201dc08703ba0fcc004802b06da082405c80890076092c09783b119da1bf4249856f009a15fc94284a7000606ac3538649011e02c420884590caa49b4251883b0b4a16241ae80bb205a46ac81c40bba38a47548d58eec816302241d8867b001200ec4b8885f06fe05b40dc408f801200ec87d90fd21ee3b6c3a182590d3d023632481ae810f021c028804c810f002401d82288057023c0158009041202e4046841b011219ec02181e50c92021c03a812f09261c5c0588115023a02ec7ef88431f0d02c6015801b0099023e015800900860794324801b00ea01347f0408d8056002402181e50c92006c046804d1f8102361da802b8012010c0f28649010e00ac00d8fc91f9619d404680bd1f75023600480751f9e3f34021841b0a861414782808101ea039c1868843020d021e015801b1f8e002402181e50c9201347e9402b8036002402181e5010e3f440048fd500ea3f5c3248fd30cea002435c81cf052a06fc7c1802b1e0d021e004804303ca1924043808d011e23e42c8823f016201d422f801b02f606bc09b8035003e161406b40b19e063f04057c6b9012f19d4058408f8012021c02181e5011a))) (q (ReplayFast.packedGroup 6 0xf40198005001600e432490d321a2011404184930199011600d81e700820004002802d1e8a01d486b8019007a431c02783c900ad00ce00d802d1e8a192406190d2805b006c0f3804100020064067807521ae3b2c86881490c3a43540168005073612fc282887710f22fd429c816123720c7c06f84130376498c719402d8036434486b90d50e86033c01a88490c9a0ed43bf80511c6610ac27d88b48033018c00d802103ce010400080191e8a209c25282ef218e2fbc719806d028608ac8dc8b0d21a1006600c85770009006600d81e70082000403a8827118e433487181251e95005628e800500260e3c00a85090a863b4415d90da802b006c28e8013000a0e3c0f3804100022ce40ed807524fa22c421e841108fa25bc06b8015009e3d3200ac47d0ebd004e28e801b03ce01040008b39071e3ebc00b8075219e433400980050182210c0838f4280272ce401a844d0c9a263c3bf88c309ea062426984d880030054002802d0066005c02280dd03ce00041e18551002500060048045003200cc00b802d002a001400087930eee1fd43bc884d104603740f390b11d7e422c2a18a5305a609f45f4925f01ae000c230809e8067011406e8015000a00b40f38fa5096a00cc0a380d718863ea2019cfa5008a037400a8005009600b200cc6490032011406e8015000a00b401984a5194e3e940a7804b896a03141668fa88067005c02280dd002a0014653843d05d6018c0194045802a00b402282210009011641380c6802b012c02c802d01ba011400a802d009a00443948c6d2312017467c838e80bb129c75f84bb120600ca026c015009a21246e3404d805a329c252838f089e053c28e806711920312025c64908d2006200ac64900321ae43e780dd005a00540e082350189011e0048078808b03740f385930b22004a016c02d01ba0ed4002801b214e006c01680dd104e3af424986730012422432480190d72191c02687c91c4a04f4019832f0f1e128c0498410805b006c02280050c9200648538fa3002e011c75e802d006601747fe87630095017600d800921123af413e845f03ce02a4062811306ba0652025c14701fd00b600d8009211209f409e816f0059011e00d90a7096a00842af40458036429c02c801b006a117c0f3804501ae011c0fe8ebc808f006c7d18009211206d40e080c4808b006c8558035001242240a38483018a3af413e83f7018600ca016d2ed117a20d2009c07b01ad001600d802d0082004c022908500be01a403080050586012a002c01b008a00b40208013210a017c0029093008e0314034806108be164413e803301c20644140404b8036012c016804100260114842805f000a3e7c02380c500d201840da845f051a035a002c01b008a00b402080dd1f3e012c02f8047018a004c842806900c201bc00283b119da15fc02e8ff90b4a01f4019804d0aad01f600d8045005a0104009908500be01a4030827d002a2d5484a406f80360114016804101ba017c02380c500d20184009908504fa00542b782b503fe3fe2025c01b005a01040228152808f006c016804500be010402c801b005a0104022806900c2004c842805f034e0d741294045808a00b40098091209d0116048801b005a01040348061002a004c85e8047029a353402285911f5a01bc0028003003a38bc0b582a50ef21ddc0008855045617cc25388370fc61e2410681df053e060c025809922c23d02037c04500db006c01680410026053485e859100d2018400a8240808b004c02290ba80d3006c009806d217a01a40168041029a16440378fad002e0a241c7406d812201b2037c02d022d01a6034806d803600b4020815c80d3006c01680410026011405540618036004c763802d0082024475c402d803601fc02180611d723b5c0168ed50166372c33682651db63b7c1c58e8480c3010c0308f9f0036010c03087871c4201b43368019212600b406e807f00de02147fc8593013a10e4034919100fa0312042c01b008609241c5809a80df010c03087871c4201b401680dd007e04ec84a406181e201fc0368013004619b4059864f047a36d4037933d05e2052c1ef833100c101fe02192e902b901b600980430bbe4212016c26d008600b41a68ff880c346f4058402d8036117c0168043004609b48498e210cda05742498eb91276003428e918b0682028a02fc01b038d0116048802d008a004c021904f1c5e3d0420790be808b004c0418043209e1aa432490c109260254676402d8026029c00e802d031602aa016c0a7004e045c3e48013092642ec06e810d1e9d004e0048043022e00ac00d80090086192400b8013041600ec016817921fa43dc87d90e91b0a3b6c2c8823f03960234721804f0a32035c44d8a7724be1ca442884e10be606642e5851f0f860d9c2d78174805b006c004803b0cea005c009820b11c60a5402f802d062a1c041448296805b002401d8675052a010c06b86b9002e004c1058087005a43b47a790e7081e462c17c8e3c805b238c33a8009008602d444d8a77000a11f428e84110caa196434882970dca0a1c1d98377014a09d2009c01b001208240be8013045638fc3e4847d00ea43d47de80170c92124c87890e50cea0a540ce90168027006c004820902fa3ef400b90ef0c9243c435c8b8d012e3d42005c02d0f0e006c01680610016010406e80130ec6) (q (ReplayFast.packedGroup 5 0x1ae4024800d0596008400d86492202446c7298eed1206165c2538518801b006c02180ed03aa1924046911300361de441b840f0b5a07aa005c0070012082c02180050016045c00686b900ca00ac00b800f03da035c206883710f2004400d8f5b1eca0f247b5401180361ddc3f1832723d6004425f82b122f6016c06f86a5063e14e40dd840f0dda498c72a401180360362007c0090086045c002800f00220734004820b1ec6010c08b802b002e16543f68f60802300240218117001e00ac00b800500220f0c5298f6e802300240218088801f00240158017000a010c00784e70111003e0e680090056005c0028779109a003c8c5928b0a3a44242078b391c99003e002802b002e1de441180090416442c43f80a0801b001c002800d001e006c0048043022e1924008803b1c96440400e82ef048900467e5812f1be9003e00680070016001400d80090086023408b8649041600ac00b81051ca6397c2fe8e60801b001c0058005001a117c0048043022e00441058649011a003c06b80ad0c8a1d4c0dc400f803612dc6a38b090b2e446a006c0050012010c08b822b007200ec324808d220e159c164400b800a001c005800d0cea0024021800f03720a7c3a88052801f006c00480650416010c009800f20d241b47c9921703ad003e00d80650026049c00780110c9207e48804013801201940078043002600ac06b8009002202042cb83c90ea20a7c13a864906ba47140738ef2802700240218052801f006c004820b0086035c007801321023e6c90b81d720ed004e00d80110012082c324911b14a6448a007c009008601cc838400d8cea003400280090086014c11580110102003c15b884e801f08e40aa400d81020ddc0e940078036003c00c8e330026414c0219089004613bc0038037005e0b3c18180051e8a3b2c863800d0755006600d800f0026414c02180b32111003e00a80130032033c08b80270086008c70f800f01ba0b3c75b8047001a0eac002400f8032004c08b80cf001e08840388004801f010c013800f1c3d006600c80290086008c01f8907000a00b40ac8076805b00a40118043050a24447fb4029802600a200cc013022e010c84540158036177c0204013802a0ed400d81e70082000400c803d005a005403a8187046a004c2358b6f10aa14e42bf80550a0208bc11687e71071005600d803303ce01040008005005a006401e8075008a438c2a1801516dd011600d803303ce01040008005005a006401e8045219a004c39940458036079c0208001006600b400c803d0b22005442a40338036079c0208001000a00b400c803d044100b600d81e7008200040168f450032) (ReplayFast.packedGroup 4 0x202440014001802a000408b8009000a008c1958009000a008c5f78009000a002c00d8043002a008c8aa847d000e070404d40078036001c0218015007e01dc01181b72156429c3f484bb00d5002e004846b0009002608b878700060054048800b0e8e000c04880088017000c00d8091002a014c011800b004a38ac85882cf1d86022c01f856f122203741e190028017006c0018023002a389485382cf1d7a022c01f856f0ca60372004c0150361001e12a80038016001c0068003006a193427a851d10920024021818d0e2e36ac9644003800e002c00680031092002402182cb0042082c0c3800f00622cdc29c864d089a0e5c471801100aa035c288897323121924725880f1dc9004600d83970012082c00f400f816e0022001c8490ace0e5c007800300a1003e226800903aa00ac0218117002e0e5c008801309b217a430784170b1e003a009c39708660dac123800e802300240ea802b0086045c00b85c9072e188c30585ff082e063c007c51d00aa2152006c007001600241cb8043001a035c385801b0012010c07682470092082c32286b903720a7c324911b1ca6444c88c84130e861f7c1ac887109610036003800b003600241058043005603b400b85990c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38700 : (runProg 6 (evenMask 217) (s38700,get4 s38700 0) p38700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h75 h89 h98 h116 h118 h119 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38700 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3543,Z7420,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z931 u81 81) u114 114),Z5070,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5872,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6784,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,Z7565,(R u65 Z232 65)⟩,⟨(R Z1119 u54 54),Z5211,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1933,Z6122,Z1933,Z1933⟩,⟨(R u118 Z2768 118),(R Z6904 u74 74),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z349,Z4772,Z7800,Z349⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5423,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6354,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3093 116),(R Z7041 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z653,Z4887,Z653,Z653⟩,⟨(R u89 Z1510 89),Z5686,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2300,(R Z6586 u119 119),Z2300,Z2300⟩,⟨Z3335,(R Z7194 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,Z7461,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z985 u81 81),Z5107,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5980,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2471 48),Z6809,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3867,Z7609,(R Z272 u5 5)⟩,⟨Z1149,Z5261,Z1149,Z1149⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6162 u123 123),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6943,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z391,Z4789,(R Z7850 u119 119),Z391⟩,⟨Z1369,Z5529,Z1369,Z1369⟩,⟨Z2143,Z6399,Z2143,Z2143⟩,⟨Z3155,Z7082,Z3155,Z3155⟩⟩,⟨⟨Z680,Z4913,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5738,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,Z6626,Z2328,Z2328⟩,⟨Z3390,(R Z7219 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z159,Z3684,Z7492,Z159⟩,⟨(R u116 Z1022 116),Z5145,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1827,(R Z6034 u74 74),Z1827,Z1827⟩,⟨(R u113 Z2511 113),(R Z6852 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3886,Z7657,Z293⟩,⟨Z1191,Z5294,Z1191,Z1191⟩,⟨Z2001,(R (R Z6218 u74 74) u119 119),Z2001,Z2001⟩,⟨Z2946,Z6968,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z544 75),Z4820,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,Z6445,Z2201,Z2201⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩,⟨⟨Z740,Z4935,Z740,Z740⟩,⟨(R u96 Z1599 96),Z5795,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2347,(R Z6714 u74 74),Z2347,Z2347⟩,⟨Z3445,(R Z7262 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z183,Z3759,(R Z7535 u119 119),Z183⟩,⟨Z1070,Z5179,Z1070,Z1070⟩,⟨Z1873,Z6076,Z1873,Z1873⟩,⟨(R u116 Z2672 116),Z6882,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z328,Z4751,Z7686,Z328⟩,⟨(R u32 Z1219 32),Z5362,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6316,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2996 u114 114),Z7009,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4859,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1476,Z5586,Z1476,Z1476⟩,⟨(R u48 Z2254 48),(R Z6478 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7150 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5050,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5834,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),Z6741,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3503,(R Z7291 u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3589,Z7426,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z936,Z5080,Z936,Z936⟩,⟨(R u98 Z1749 98),Z5907,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2433 112),Z6790,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3852,Z7571,(R u65 Z239 65)⟩,⟨Z1126,Z5230,Z1126,Z1126⟩,⟨(R (R Z1950 u34 34) u54 54),Z6136,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2776 118),(R Z6910 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z353,Z4776,(R (R Z7813 u119 119) u123 123),Z353⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5459,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2084,Z6368,Z2084,Z2084⟩,⟨Z3108,(R (R Z7049 u74 74) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z660,Z4897,Z660,Z660⟩,⟨(R u32 Z1520 32),Z5701,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2307,(R Z6596 u123 123),Z2307,Z2307⟩,⟨Z3351,(R (R Z7200 u74 74) u123 123),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,Z7467,(R u65 Z117 65)⟩,⟨Z991,Z5114,Z991,Z991⟩,⟨Z1796,Z5994,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6815,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z281,Z3871,Z7615,Z281⟩,⟨Z1160,Z5265,Z1160,Z1160⟩,⟨Z1978,(R Z6174 u74 74),Z1978,Z1978⟩,⟨(R (R Z2861 u52 52) u54 54),Z6947,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z403,Z4795,Z403,Z403⟩,⟨(R Z1385 u11 11),Z5537,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u98 Z2164 98),Z6404,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3165,Z7088,Z3165,Z3165⟩⟩,⟨⟨Z695,Z4918,Z695,Z695⟩,⟨(R u96 Z1558 96),Z5744,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z6652,Z2333,Z2333⟩,⟨Z3397,(R (R Z7225 u74 74) u123 123),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3703,Z7498,(R Z163 u3 3)⟩,⟨(R u116 Z1028 116),Z5153,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z1845 98),Z6048,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6859 u119 119),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z297,Z4736,(R Z7663 u119 119),Z297⟩,⟨(R Z1198 u119 119),Z5305,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2010,(R Z6230 u74 74),Z2010,Z2010⟩,⟨(R u50 Z2961 50),Z6974,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u75 Z555 75),Z4824,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1440 96),Z5571,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2219 75),Z6457,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3235,Z7115,Z3235,Z3235⟩⟩,⟨⟨(R u75 Z763 75),Z4950,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6719,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3452,(R (R Z7268 u74 74) u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z7539,Z187⟩,⟨Z1083,Z5186,Z1083,Z1083⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6094 u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6887,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z333,Z4757,Z7773,Z333⟩,⟨(R u96 Z1235 96),Z5380,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z6324,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,Z7015,Z3006,Z3006⟩⟩,⟨⟨Z618,Z4864,Z618,Z618⟩,⟨Z1486,Z5631,Z1486,Z1486⟩,⟨(R u48 Z2261 48),(R Z6485 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,(R Z7156 u123 123),Z3319,Z3319⟩⟩,⟨⟨Z894,Z5057,Z894,Z894⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z6751 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3510,Z7402,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7432 u123 123),(R u1 Z38 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5087,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5958,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2437 112),Z6794,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z260,Z3857,Z7597,Z260⟩,⟨(R u118 Z1131 118),Z5234,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u98 Z1955 98),Z6142,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6916 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z366,Z4780,(R Z7817 u123 123),Z366⟩,⟨(R Z1330 u25 25),Z5487,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6385 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7068,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4904,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5712,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,Z6602,Z2312,Z2312⟩,⟨Z3359,(R Z7206 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,Z7473,(R u65 Z127 65)⟩,⟨Z1010,Z5131,Z1010,Z1010⟩,⟨Z1808,Z6002,Z1808,Z1808⟩,⟨(R u112 Z2479 112),Z6821,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z285,Z3875,(R (R Z7628 u119 119) u123 123),Z285⟩,⟨Z1167,Z5277,Z1167,Z1167⟩,⟨Z1987,(R Z6185 u74 74),Z1987,Z1987⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6955 u119 119),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z471,Z4799,Z471,Z471⟩,⟨(R u89 Z1397 89),Z5547,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u98 Z2170 98),Z6420,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3182 u54 54),Z7095,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z718 u74 74),Z4923,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1573 32),Z5751,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R (R Z6696 u119 119) u123 123),Z2339,Z2339⟩,⟨Z3417,(R Z7231 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z173,Z3710,Z7504,Z173⟩,⟨(R u116 Z1034 116),Z5165,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1852 116),Z6054,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2617 113),(R Z6865 u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z4742,(R Z7669 u119 119),Z308⟩,⟨(R u32 Z1203 32),Z5312,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨Z2975,(R Z6980 u123 123),Z2975,Z2975⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4846,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5576,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2230 75),Z6461,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3260 u123 123),Z7138,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u75 Z768 75),Z5001,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1607 96),Z5825,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R Z6727 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R (R Z7274 u74 74) u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z191,Z3821,Z7545,Z191⟩,⟨(R Z1091 u81 81),Z5194,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1912,(R Z6104 u74 74),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6893,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z340,Z4763,Z7779,Z340⟩,⟨(R u96 Z1242 96),Z5396,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6340,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7021,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4876,Z634,Z634⟩,⟨(R u89 Z1499 89),Z5670,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),Z6490,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7169 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u50 Z899 50),Z5062,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1647 96),Z5858,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R Z6757 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3521,Z7408,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7457 u119 119),(R u65 Z62 65)⟩,⟨Z979,Z5097,Z979,Z979⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R Z5964 u74 74),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u48 Z2462 48),(R Z6802 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z267,Z3862,(R Z7603 u123 123),Z267⟩,⟨(R u118 Z1140 118),Z5254,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1959,(R Z6154 u119 119),Z1959,Z1959⟩,⟨Z2796,Z6937,Z2796,Z2796⟩⟩,⟨⟨Z379,Z4784,(R Z7830 u123 123),Z379⟩,⟨(R u89 Z1340 89),Z5513,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6392,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3141,Z7075,Z3141,Z3141⟩⟩,⟨⟨Z676,Z4908,Z676,Z676⟩,⟨(R u32 Z1534 32),Z5727,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,(R Z6615 u119 119),Z2318,Z2318⟩,⟨Z3380,(R (R Z7213 u74 74) u123 123),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7486 u123 123),Z141⟩,⟨Z1017,Z5139,Z1017,Z1017⟩,⟨(R Z1815 u97 97),(R Z6022 u123 123),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6827 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z289,Z3879,(R Z7632 u123 123),Z289⟩,⟨Z1180,Z5287,Z1180,Z1180⟩,⟨Z1991,(R Z6198 u74 74),Z1991,Z1991⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6962,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z480 u9 9),Z4816,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1418 32),Z5560,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R Z6436 u119 119),Z2189,Z2189⟩,⟨(R u118 Z3201 118),(R Z7103 u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z723 u74 74),Z4929,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),Z5772,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,Z6706,Z2343,Z2343⟩,⟨Z3437,(R Z7237 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z179,Z3733,(R Z7510 u123 123),Z179⟩,⟨(R (R Z1063 u5 5) u17 17),Z5172,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6068,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 Z2662 116),(R Z6878 u119 119),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4746,(R Z7682 u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z5338,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u119 119),Z6304,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2988,(R Z7005 u119 119),Z2988,Z2988⟩⟩,⟨⟨Z565,Z4853,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5582,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z6466,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7144,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5019,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1630 32),Z5829,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2376 112),Z6735,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3496,(R (R Z7287 u74 74) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3825,(R Z7561 u119 119),(R u65 Z225 65)⟩,⟨Z1096,Z5204,Z1096,Z1096⟩,⟨(R Z1922 u97 97),Z6114,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2725 113),(R Z6899 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z4768,(R (R Z7792 u119 119) u123 123),Z344⟩,⟨Z1250,Z5413,Z1250,Z1250⟩,⟨(R u112 Z2064 112),Z6348,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3056,(R Z7034 u123 123),Z3056,Z3056⟩⟩,⟨⟨Z646,Z4881,Z646,Z646⟩,⟨(R u89 Z1504 89),Z5681,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2285 112),Z6572,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3327,(R Z7188 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z921,Z5066,Z921,Z921⟩,⟨(R u96 Z1651 96),Z5867,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z6763 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3528,Z7414,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R Z7421 u123 123),(R u65 Z19 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5071,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5883,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6785,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7566 u123 123),(R u65 Z233 65)⟩,⟨(R Z1121 u54 54),Z5217,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1945 u34 34) u54 54),Z6124,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u118 Z2769 118),(R Z6905 u74 74),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z350,Z4773,(R Z7801 u123 123),Z350⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5427,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2074 112),Z6365,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3094,(R Z7044 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z654,Z4889,Z654,Z654⟩,⟨(R u89 Z1511 89),Z5689,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2304,(R Z6588 u119 119),Z2304,Z2304⟩,⟨Z3337,(R Z7195 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3651,(R Z7464 u119 119),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z986 u81 81),Z5108,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5981,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6810,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z275,Z3868,(R Z7610 u123 123),Z275⟩,⟨Z1154,Z5262,Z1154,Z1154⟩,⟨(R u98 Z1968 98),(R Z6164 u123 123),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6944 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z392,Z4791,(R Z7852 u123 123),Z392⟩,⟨Z1378,Z5531,Z1378,Z1378⟩,⟨Z2146,Z6400,Z2146,Z2146⟩,⟨Z3156,Z7083,Z3156,Z3156⟩⟩,⟨⟨Z681,Z4915,Z681,Z681⟩,⟨(R u96 Z1549 96),Z5741,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,Z6628,Z2329,Z2329⟩,⟨Z3393,(R Z7220 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3697,Z7493,Z160⟩,⟨Z1023,Z5146,Z1023,Z1023⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6036 u74 74),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2512 113),Z6853,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z4733,(R Z7658 u123 123),Z294⟩,⟨Z1195,Z5298,Z1195,Z1195⟩,⟨Z2002,(R (R Z6220 u74 74) u119 119),Z2002,Z2002⟩,⟨(R u50 Z2957 50),(R Z6969 u123 123),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u75 Z545 75),Z4821,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1430 32),Z5565,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3222,Z7110,Z3222,Z3222⟩⟩,⟨⟨(R Z747 u11 11),Z4941,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1600 96),Z5810,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z6716,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3446,(R (R Z7263 u74 74) u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z184,Z3760,Z7536,Z184⟩,⟨Z1071,Z5183,Z1071,Z1071⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6086 u119 119),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2673 116),(R Z6883 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z329,Z4752,(R Z7687 u123 123),Z329⟩,⟨(R u32 Z1221 32),Z5368,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6318,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2997 u114 114),(R Z7012 u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z591,Z4860,Z591,Z591⟩,⟨Z1480,Z5597,Z1480,Z1480⟩,⟨(R u48 Z2255 48),(R Z6480 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7151,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5052,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1639 32),Z5836,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2387 112),(R Z6744 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3505,(R (R Z7292 u74 74) u123 123),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z7427,Z35⟩,⟨Z941,Z5081,Z941,Z941⟩,⟨(R u98 Z1751 98),(R Z5938 u119 119),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2434 112),(R Z6791 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z244,Z3854,(R Z7574 u119 119),Z244⟩,⟨Z1127,Z5231,Z1127,Z1127⟩,⟨(R u98 Z1951 98),Z6138,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 Z2780 118),(R (R Z6913 u74 74) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z354,Z4777,(R Z7814 u119 119),Z354⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨(R (R Z2104 u33 33) u57 57),Z6370,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3109,(R Z7050 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z664,Z4899,Z664,Z664⟩,⟨(R u32 Z1521 32),Z5704,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,Z6598,Z2308,Z2308⟩,⟨Z3352,(R Z7201 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R Z7470 u119 119),(R u65 Z118 65)⟩,⟨Z992,Z5116,Z992,Z992⟩,⟨Z1798,Z5996,Z1798,Z1798⟩,⟨(R u112 Z2476 112),(R Z6816 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z282,Z3872,(R Z7616 u123 123),Z282⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z1980,(R Z6178 u74 74),Z1980,Z1980⟩,⟨(R Z2864 u54 54),Z6950,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z404,Z4796,Z404,Z404⟩,⟨(R u89 Z1388 89),Z5538,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2165,Z6414,Z2165,Z2165⟩,⟨(R Z3179 u54 54),(R Z7091 u119 119),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z697,Z4920,Z697,Z697⟩,⟨(R u96 Z1559 96),Z5745,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,(R Z6690 u119 119),Z2334,Z2334⟩,⟨Z3399,(R Z7226 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3704,(R Z7499 u123 123),(R Z164 u3 3)⟩,⟨Z1029,Z5155,Z1029,Z1029⟩,⟨(R u98 Z1846 98),Z6050,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z6860,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z298,Z4737,Z7664,Z298⟩,⟨(R Z1199 u119 119),Z5306,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2014,Z6293,Z2014,Z2014⟩,⟨Z2962,Z6975,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z557 75),Z4825,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1444 96),Z5573,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2224 75),Z6458,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3236,(R Z7116 u123 123),Z3236,Z3236⟩⟩,⟨⟨Z765,Z4971,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5819,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z6722,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3456,(R Z7269 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z188,Z3764,(R Z7542 u119 119),Z188⟩,⟨Z1084,Z5188,Z1084,Z1084⟩,⟨Z1899,Z6098,Z1899,Z1899⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6888,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z334,Z4758,(R Z7774 u123 123),Z334⟩,⟨(R u96 Z1236 96),Z5390,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6334 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z7018 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z621,Z4866,Z621,Z621⟩,⟨(R Z1489 u25 25),Z5646,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2269 112),(R Z6486 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,Z7157,Z3320,Z3320⟩⟩,⟨⟨Z895,Z5058,Z895,Z895⟩,⟨(R u96 Z1644 96),Z5852,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R Z6752 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3514,Z7403,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3618,Z7433,(R u1 Z40 1)⟩,⟨Z967,Z5088,Z967,Z967⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5959,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u48 Z2456 48),Z6797,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z261,Z3859,Z7598,Z261⟩,⟨(R u118 Z1134 118),Z5236,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6143,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6932,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z374,Z4781,(R Z7827 u119 119),Z374⟩,⟨(R u89 Z1335 89),Z5502,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2110,(R Z6386 u119 119),Z2110,Z2110⟩,⟨(R (R Z3127 u53 53) u57 57),Z7069,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z669 u73 73),Z4905,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5720,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,Z6604,Z2313,Z2313⟩,⟨Z3372,(R Z7207 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3666,(R Z7483 u119 119),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1014 u52 52),Z5134,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1812 u97 97),(R Z6014 u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2480 112),Z6822,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z286,Z3876,(R Z7629 u119 119),Z286⟩,⟨Z1173,Z5280,Z1173,Z1173⟩,⟨Z1988,(R Z6186 u74 74),Z1988,Z1988⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6957 u123 123),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z472,Z4803,Z472,Z472⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5549,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u98 Z2176 98),Z6422,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3184 u54 54),Z7098,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z719 u74 74),Z4924,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1575 32),Z5752,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,(R Z6700 u119 119),Z2340,Z2340⟩,⟨Z3420,(R (R Z7234 u74 74) u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z174,Z3712,Z7505,Z174⟩,⟨Z1036,Z5167,Z1036,Z1036⟩,⟨(R u116 Z1854 116),Z6056,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2659 116),Z6866,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z309,Z4743,Z7670,Z309⟩,⟨(R u32 Z1206 32),Z5330,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u119 119),Z6300,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2976,Z6981,Z2976,Z2976⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4847,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1451 96),Z5577,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2233 75),Z6462,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R Z3262 u119 119) u123 123),(R Z7141 u119 119),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z774,Z5007,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5826,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R Z6729 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R Z7275 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z192,Z3822,(R Z7548 u119 119),Z192⟩,⟨(R Z1093 u81 81),Z5198,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1918 u97 97),Z6110,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6894,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z341,Z4764,(R Z7780 u123 123),Z341⟩,⟨(R u96 Z1244 96),Z5399,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z6342 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7031 u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4877,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1500,Z5671,Z1500,Z1500⟩,⟨(R u112 Z2279 112),Z6492,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3324,(R Z7170 u123 123),Z3324,Z3324⟩⟩,⟨⟨(R u50 Z902 50),Z5063,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1648 96),Z5859,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R (R Z6760 u74 74) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3522,(R Z7409 u123 123),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3644,Z7458,(R u65 Z64 65)⟩,⟨Z980,Z5100,Z980,Z980⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u48 Z2464 48),(R Z6804 u123 123),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z268 u5 5),Z3863,Z7604,(R Z268 u5 5)⟩,⟨(R u118 Z1141 118),Z5255,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1960 118),(R Z6156 u119 119),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2797,Z6938,Z2797,Z2797⟩⟩,⟨⟨Z380,Z4785,Z7831,Z380⟩,⟨(R u89 Z1342 89),Z5524,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6394 u123 123),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3147,(R Z7078 u119 119),Z3147,Z3147⟩⟩,⟨⟨Z677,Z4910,Z677,Z677⟩,⟨(R u32 Z1535 32),Z5730,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,(R Z6616 u119 119),Z2319,Z2319⟩,⟨Z3384,(R Z7214 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z154,Z3675,Z7487,Z154⟩,⟨Z1018,Z5141,Z1018,Z1018⟩,⟨(R Z1817 u97 97),Z6026,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2484 112),Z6828,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z290,Z3880,Z7652,Z290⟩,⟨Z1185,Z5288,Z1185,Z1185⟩,⟨Z1993,(R Z6200 u74 74),Z1993,Z1993⟩,⟨(R u113 Z2936 113),Z6963,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z481 u9 9),Z4817,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,Z6440,Z2191,Z2191⟩,⟨(R u118 Z3202 118),Z7104,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z724,Z4932,Z724,Z724⟩,⟨(R u32 Z1579 32),Z5784,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2344,Z6708,Z2344,Z2344⟩,⟨Z3439,(R Z7257 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z180,Z3735,Z7511,Z180⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5173,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1859 98),Z6070,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u116 Z2663 116),(R (R Z6879 u119 119) u123 123),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4747,(R (R Z7683 u119 119) u123 123),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5339,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2028 u119 119),Z6313,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2991,Z7006,Z2991,Z2991⟩⟩,⟨⟨Z579,Z4854,Z579,Z579⟩,⟨(R u96 Z1458 96),Z5583,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6467,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7145,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5028,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1634 32),Z5830,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),Z6736,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3498,(R (R (R Z7288 u74 74) u119 119) u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3826,(R (R Z7562 u119 119) u123 123),(R u65 Z226 65)⟩,⟨Z1100,Z5205,Z1100,Z1100⟩,⟨(R Z1923 u97 97),Z6118,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2726 113),Z6900,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z346,Z4769,(R Z7794 u123 123),Z346⟩,⟨(R u89 Z1281 89),Z5414,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),Z6349,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3074 u52 52),Z7035,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z647,Z4882,Z647,Z647⟩,⟨(R u89 Z1505 89),Z5683,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2286 112),Z6574,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R Z7189 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z923,Z5067,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5868,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6779,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3530,Z7415,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7422,(R u65 Z20 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5072,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5895,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6786,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,Z7569,(R u65 Z237 65)⟩,⟨Z1122,Z5225,Z1122,Z1122⟩,⟨(R Z1946 u34 34),Z6133,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u118 Z2774 118),(R Z6908 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z351,Z4774,Z7802,Z351⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5430,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),Z6366,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u123 123),(R Z7045 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z658,Z4892,Z658,Z658⟩,⟨Z1512,Z5691,Z1512,Z1512⟩,⟨Z2305,Z6591,Z2305,Z2305⟩,⟨Z3339,(R (R Z7198 u74 74) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,Z7465,(R u65 Z115 65)⟩,⟨(R Z988 u81 81),Z5111,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5982,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6811,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z276,Z3869,Z7611,Z276⟩,⟨Z1155,Z5263,Z1155,Z1155⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6166,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6945,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z400,Z4792,Z400,Z400⟩,⟨(R (R Z1381 u11 11) u25 25),Z5534,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2159,Z6401,Z2159,Z2159⟩,⟨Z3157,Z7086,Z3157,Z3157⟩⟩,⟨⟨Z688,Z4916,Z688,Z688⟩,⟨(R u96 Z1556 96),Z5742,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,(R Z6640 u119 119),Z2330,Z2330⟩,⟨Z3394,(R (R Z7223 u74 74) u119 119),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z161,Z3699,Z7494,Z161⟩,⟨(R u116 Z1024 116),Z5147,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1843 u52 52),Z6042,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2515 113),Z6855,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z4734,Z7659,Z295⟩,⟨(R Z1196 u119 119),Z5303,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2004,(R Z6224 u74 74),Z2004,Z2004⟩,⟨Z2958,Z6970,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z547 75),Z4822,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1431 32),Z5568,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2206,Z6447,Z2206,Z2206⟩,⟨Z3224,Z7111,Z3224,Z3224⟩⟩,⟨⟨(R Z749 u11 11),Z4947,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1601 96),Z5813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6717,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3447,(R Z7264 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z185,Z3761,(R Z7537 u123 123),Z185⟩,⟨Z1076,Z5184,Z1076,Z1076⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6088 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z6884 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z330,Z4754,Z7769,Z330⟩,⟨(R u96 Z1229 96),Z5374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6320,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2998 u114 114),Z7013,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 Z600 75),Z4861,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1481,Z5603,Z1481,Z1481⟩,⟨(R u48 Z2259 48),Z6481,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7154 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5053,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1640 32),Z5837,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z6745,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3506,Z7398,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7430 u119 119),(R u1 Z36 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5083,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1753 98),Z5954,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2435 112),Z6792,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z247,Z3855,Z7575,Z247⟩,⟨(R u118 Z1128 118),Z5232,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1953 118),Z6140,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6914 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z356,Z4778,(R Z7815 u123 123),Z356⟩,⟨Z1324,Z5483,Z1324,Z1324⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6372,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R Z7051 u74 74) u123 123),Z3115,Z3115⟩⟩,⟨⟨(R Z665 u73 73),Z4900,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,Z6600,Z2310,Z2310⟩,⟨Z3355,(R Z7202 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3660,Z7471,(R u75 (R u65 Z125 65) 75)⟩,⟨Z995,Z5122,Z995,Z995⟩,⟨Z1799,Z5998,Z1799,Z1799⟩,⟨(R u112 Z2477 112),Z6817,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z283,Z3873,Z7617,Z283⟩,⟨Z1164,Z5267,Z1164,Z1164⟩,⟨Z1983,(R Z6182 u74 74),Z1983,Z1983⟩,⟨(R Z2865 u52 52),Z6951,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z405,Z4797,Z405,Z405⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5540,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u98 Z2167 98),Z6416,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3180 u54 54),(R Z7093 u123 123),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z705,Z4921,Z705,Z705⟩,⟨(R u96 Z1560 96),Z5746,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,(R Z6692 u119 119),Z2335,Z2335⟩,⟨Z3412,(R Z7229 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3706,Z7500,(R Z165 u3 3)⟩,⟨(R u116 Z1030 116),Z5160,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6052,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6861 u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z299,Z4738,(R Z7665 u123 123),Z299⟩,⟨(R Z1200 u119 119),Z5308,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2016,Z6294,Z2016,Z2016⟩,⟨Z2965,(R Z6978 u119 119),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z558 75),Z4830,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1445 96),Z5574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z6459,Z2226,Z2226⟩,⟨(R (R Z3258 u119 119) u123 123),Z7117,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z766,Z4975,Z766,Z766⟩,⟨(R u96 Z1605 96),Z5823,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6723,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3460,(R (R Z7270 u74 74) u123 123),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z189,Z3780,Z7543,Z189⟩,⟨(R Z1089 u81 81),Z5189,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1901,Z6100,Z1901,Z1901⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6889,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z335,Z4760,Z7775,Z335⟩,⟨(R u96 Z1238 96),Z5393,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6336 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z7019,Z3018,Z3018⟩⟩,⟨⟨Z622,Z4868,Z622,Z622⟩,⟨(R u89 Z1497 89),Z5649,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2273 112),(R Z6488 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R Z7167 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u50 Z896 50),Z5059,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1645 96),Z5855,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z6755 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3515,Z7404,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3619,Z7453,(R u1 Z41 1)⟩,⟨Z968,Z5091,Z968,Z968⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5960,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),Z6798,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z262,Z3860,(R Z7601 u119 119),Z262⟩,⟨(R u118 Z1137 118),Z5239,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z1957 98),Z6144,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6933,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z377,Z4782,(R (R Z7828 u119 119) u123 123),Z377⟩,⟨(R u89 Z1337 89),Z5505,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6387 u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7073,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4906,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5724,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R Z6613 u119 119),Z2314,Z2314⟩,⟨Z3375,(R Z7208 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3668,(R (R Z7484 u119 119) u123 123),(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z1015 u52 52),Z5136,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1813 u97 97),(R Z6016 u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2481 112),(R Z6825 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3877,(R Z7630 u123 123),Z287⟩,⟨Z1175,Z5285,Z1175,Z1175⟩,⟨Z1989,(R Z6188 u74 74),Z1989,Z1989⟩,⟨(R u113 Z2924 113),Z6958,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z475,Z4805,Z475,Z475⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5558,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u98 Z2179 98),Z6424,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u118 Z3189 118),Z7099,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4926,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1576 32),Z5766,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,(R Z6702 u123 123),Z2341,Z2341⟩,⟨Z3433,(R Z7235 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3713,(R Z7508 u119 119),Z176⟩,⟨Z1042,Z5168,Z1042,Z1042⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6065,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2660 116),(R Z6867 u123 123),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z310,Z4744,(R Z7671 u123 123),Z310⟩,⟨(R u32 Z1209 32),Z5332,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z6301,Z2025,Z2025⟩,⟨Z2984,Z7001,Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4848,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5580,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2236 u123 123),Z6464,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3264,Z7142,Z3264,Z3264⟩⟩,⟨⟨Z777,Z5014,Z777,Z777⟩,⟨Z1624,Z5827,Z1624,Z1624⟩,⟨(R u48 Z2364 48),(R Z6731 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,(R (R Z7276 u74 74) u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z193,Z3823,(R Z7550 u123 123),Z193⟩,⟨(R Z1094 u81 81),Z5201,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1919 u97 97),Z6112,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6897 u119 119),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z342,Z4766,Z7781,Z342⟩,⟨(R u96 Z1245 96),Z5401,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6344 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7032 u119 119) u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4878,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1502,Z5679,Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z6569,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,Z7171,Z3325,Z3325⟩⟩,⟨⟨(R Z904 u17 17),Z5064,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1649 96),Z5862,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z6761 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3524,Z7410,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,(R Z7459 u123 123),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z983 u81 81),Z5101,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z6805,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z269 u5 5),Z3864,Z7605,(R Z269 u5 5)⟩,⟨Z1142,Z5257,Z1142,Z1142⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6158,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2807,Z6939,Z2807,Z2807⟩⟩,⟨⟨Z382,Z4786,(R Z7832 u123 123),Z382⟩,⟨(R Z1359 u74 74),Z5526,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2136,Z6397,Z2136,Z2136⟩,⟨Z3152,Z7079,Z3152,Z3152⟩⟩,⟨⟨Z678,Z4911,Z678,Z678⟩,⟨(R u96 Z1546 96),Z5731,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,Z6620,Z2326,Z2326⟩,⟨Z3385,(R Z7215 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z157,Z3677,(R Z7488 u123 123),Z157⟩,⟨(R u116 Z1019 116),Z5143,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z6029,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6848,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z291,Z3881,Z7653,Z291⟩,⟨Z1186,Z5289,Z1186,Z1186⟩,⟨Z1994,(R Z6202 u74 74),Z1994,Z1994⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6964,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z482 u9 9),Z4818,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,(R Z6442 u123 123),Z2192,Z2192⟩,⟨Z3203,(R Z7105 u123 123),Z3203,Z3203⟩⟩,⟨⟨Z738,Z4933,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5785,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,(R Z6712 u123 123),Z2345,Z2345⟩,⟨Z3441,(R Z7258 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z181,Z3756,Z7531,Z181⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5174,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6072,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2664 116),(R Z6880 u119 119),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4749,(R Z7684 u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5359,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2029 u119 119),Z6314,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2993 u114 114),(R Z7007 u123 123),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z580,Z4857,Z580,Z580⟩,⟨Z1466,Z5584,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z6468,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7148 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5032,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5831,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z6739,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3500,(R (R Z7289 u74 74) u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3827,(R Z7563 u119 119),(R u65 Z227 65)⟩,⟨Z1101,Z5206,Z1101,Z1101⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨(R u118 Z2763 118),(R Z6902 u74 74),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z347,Z4770,Z7795,Z347⟩,⟨(R u89 Z1284 89),Z5417,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2067 112),Z6350,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u52 52),(R Z7039 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z648,Z4884,Z648,Z648⟩,⟨Z1508,Z5684,Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z6576,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,(R Z7190 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z926,Z5068,Z926,Z926⟩,⟨(R u96 Z1653 96),Z5870,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6780,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,Z7416,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7425,(R u65 Z24 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5077,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5903,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z6789 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,Z7570,(R u65 Z238 65)⟩,⟨(R u118 Z1125 118),Z5227,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1948 u54 54),Z6134,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2775 118),(R Z6909 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z352,Z4775,(R Z7812 u119 119),Z352⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5453,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2083,Z6367,Z2083,Z2083⟩,⟨Z3105,(R Z7046 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z659,Z4896,Z659,Z659⟩,⟨Z1516,Z5692,Z1516,Z1516⟩,⟨Z2306,Z6592,Z2306,Z2306⟩,⟨Z3341,(R Z7199 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3654,(R Z7466 u123 123),(R u75 (R u65 Z116 65) 75)⟩,⟨Z989,Z5113,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5984,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6814 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z277,Z3870,(R Z7614 u119 119),Z277⟩,⟨Z1159,Z5264,Z1159,Z1159⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨Z2840,Z6946,Z2840,Z2840⟩⟩,⟨⟨Z401,Z4794,Z401,Z401⟩,⟨(R (R Z1383 u11 11) u25 25),Z5536,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R Z2162 u34 34),Z6402,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩,⟨⟨Z694,Z4917,Z694,Z694⟩,⟨(R u96 Z1557 96),Z5743,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,(R Z6648 u123 123),Z2332,Z2332⟩,⟨Z3395,(R Z7224 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3701,(R Z7497 u119 119),(R Z162 u3 3)⟩,⟨(R u116 Z1025 116),Z5148,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6046,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6856,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z296,Z4735,Z7660,Z296⟩,⟨(R Z1197 u119 119),Z5304,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2007,(R (R Z6226 u74 74) u123 123),Z2007,Z2007⟩,⟨Z2959,Z6973,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z548 75),Z4823,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1432 32),Z5570,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z6448,Z2217,Z2217⟩,⟨Z3234,(R Z7114 u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z761 75),Z4948,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1602 96),Z5815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6718,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3451,(R Z7265 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z186,Z3762,Z7538,Z186⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6092,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6886,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z332,Z4755,(R Z7772 u119 119),Z332⟩,⟨(R u96 Z1232 96),Z5378,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6322,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z7014 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R Z617 u74 74),Z4863,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1482,Z5624,Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z6484,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩,⟨⟨Z883,Z5056,Z883,Z883⟩,⟨(R u32 Z1642 32),Z5848,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R Z6750 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3509,Z7399,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,Z7431,(R u1 Z37 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5086,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1756 98),Z5956,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2436 112),Z6793,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z259,Z3856,Z7577,Z259⟩,⟨(R u118 Z1130 118),Z5233,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1954,Z6141,Z1954,Z1954⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6915 u74 74) u123 123),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z359,Z4779,Z7816,Z359⟩,⟨Z1327,Z5484,Z1327,Z1327⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6373,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R Z7052 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z666 u73 73),Z4903,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1523 32),Z5707,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z6601,Z2311,Z2311⟩,⟨Z3357,(R Z7203 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7472 u123 123),(R u65 Z126 65)⟩,⟨Z997,Z5130,Z997,Z997⟩,⟨Z1801,Z6000,Z1801,Z1801⟩,⟨(R u112 Z2478 112),Z6820,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z284,Z3874,(R Z7627 u119 119),Z284⟩,⟨Z1165,Z5273,Z1165,Z1165⟩,⟨Z1984,(R Z6184 u74 74),Z1984,Z1984⟩,⟨(R (R Z2866 u52 52) u54 54),Z6952,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z470,Z4798,Z470,Z470⟩,⟨(R u75 Z1394 75),Z5541,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2168,Z6418,Z2168,Z2168⟩,⟨Z3181,Z7094,Z3181,Z3181⟩⟩,⟨⟨Z706,Z4922,Z706,Z706⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R (R Z6694 u119 119) u123 123),Z2338,Z2338⟩,⟨Z3415,(R Z7230 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z172,Z3708,Z7503,Z172⟩,⟨(R u116 Z1031 116),Z5164,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1848 98),Z6053,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6862,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z300,Z4740,Z7666,Z300⟩,⟨Z1201,Z5309,Z1201,Z1201⟩,⟨Z2018,Z6295,Z2018,Z2018⟩,⟨(R u50 Z2966 50),Z6979,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4833,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5575,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),Z6460,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3259 u119 119) u123 123),Z7137,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R u75 Z767 75),Z4998,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1606 96),Z5824,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6724,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3462,(R Z7271 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z190,Z3820,(R Z7544 u123 123),Z190⟩,⟨(R Z1090 u81 81),Z5192,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1906,(R Z6102 u74 74),Z1906,Z1906⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6892,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z336,Z4761,(R Z7778 u119 119),Z336⟩,⟨(R u96 Z1241 96),Z5395,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z6338,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7020 u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4875,Z628,Z628⟩,⟨(R u89 Z1498 89),Z5652,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2274 112),Z6489,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,(R (R Z7168 u119 119) u123 123),Z3322,Z3322⟩⟩,⟨⟨(R u50 Z898 50),Z5060,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z6756 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3519,(R Z7407 u119 119),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3620,Z7454,(R u1 Z43 1)⟩,⟨Z971,Z5092,Z971,Z971⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R Z5962 u74 74),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u48 Z2460 48),Z6799,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z263,Z3861,Z7602,Z263⟩,⟨(R u118 Z1139 118),Z5242,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1958 118),(R Z6153 u119 119),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2795,Z6934,Z2795,Z2795⟩⟩,⟨⟨Z378,Z4783,(R Z7829 u119 119),Z378⟩,⟨(R u89 Z1338 89),Z5508,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6388 u119 119),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7074,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4907,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5726,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,(R Z6614 u119 119),Z2315,Z2315⟩,⟨Z3378,(R (R Z7211 u74 74) u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R Z7485 u119 119),(R u65 Z130 65)⟩,⟨Z1016,Z5137,Z1016,Z1016⟩,⟨(R Z1814 u97 97),Z6020,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2482 112),Z6826,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z288,Z3878,Z7631,Z288⟩,⟨Z1177,Z5286,Z1177,Z1177⟩,⟨Z1990,(R Z6197 u74 74),Z1990,Z1990⟩,⟨(R u113 Z2927 113),Z6959,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z477,Z4812,Z477,Z477⟩,⟨(R u75 Z1403 75),Z5559,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2185 u74 74),(R Z6434 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u118 Z3193 118),Z7100,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z721,Z4927,Z721,Z721⟩,⟨(R u32 Z1577 32),Z5770,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,(R Z6704 u123 123),Z2342,Z2342⟩,⟨Z3434,(R (R Z7236 u74 74) u123 123),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z178,Z3715,Z7509,Z178⟩,⟨Z1044,Z5171,Z1044,Z1044⟩,⟨(R u98 Z1857 98),Z6066,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2661 116),Z6868,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z320,Z4745,Z7672,Z320⟩,⟨(R u32 Z1210 32),Z5333,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2026 u119 119),Z6302,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2985,Z7002,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4851,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6465,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7143 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5017,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5828,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z6734,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3495,(R Z7277 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3824,Z7551,(R u65 Z221 65)⟩,⟨Z1095,Z5203,Z1095,Z1095⟩,⟨(R Z1920 u97 97),Z6113,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2724 113),Z6898,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z343,Z4767,(R Z7791 u119 119),Z343⟩,⟨(R u96 Z1247 96),Z5411,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),Z6346,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R Z7033 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4880,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u89 Z1503 89),Z5680,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2281 112),Z6570,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R Z7172 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z920,Z5065,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5865,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R (R Z6762 u74 74) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3525,Z7411,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3647,Z7460,(R u65 Z67 65)⟩,⟨(R Z984 u81 81),Z5106,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5978,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6806,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3866,(R Z7608 u119 119),(R Z270 u5 5)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨(R u98 Z1963 98),Z6160,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6942 u119 119),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z385,Z4788,(R (R Z7849 u119 119) u123 123),Z385⟩,⟨Z1360,Z5528,Z1360,Z1360⟩,⟨Z2140,Z6398,Z2140,Z2140⟩,⟨Z3153,(R Z7080 u123 123),Z3153,Z3153⟩⟩,⟨⟨Z679,Z4912,Z679,Z679⟩,⟨(R u96 Z1547 96),Z5733,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R Z6624 u123 123),Z2327,Z2327⟩,⟨Z3388,(R Z7218 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3683,Z7489,Z158⟩,⟨Z1021,Z5144,Z1021,Z1021⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u112 Z2487 112),Z6849,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z292,Z3885,(R Z7656 u119 119),Z292⟩,⟨Z1188,Z5291,Z1188,Z1188⟩,⟨Z1996,(R Z6206 u74 74),Z1996,Z1996⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6967 u119 119),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4819,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2197,(R Z6444 u123 123),Z2197,Z2197⟩,⟨Z3207,Z7106,Z3207,Z3207⟩⟩,⟨⟨Z739,Z4934,Z739,Z739⟩,⟨(R u32 Z1582 32),Z5788,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2346,Z6713,Z2346,Z2346⟩,⟨Z3443,(R (R Z7261 u74 74) u119 119),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z182,Z3758,Z7532,Z182⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5177,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u116 Z2671 116),(R Z6881 u123 123),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4750,(R Z7685 u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5361,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z6315,Z2030,Z2030⟩,⟨(R Z2994 u114 114),Z7008,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z588 u11 11),Z4858,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1475,Z5585,Z1475,Z1475⟩,⟨(R u48 Z2253 48),(R Z6477 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7149,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5043,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1637 32),Z5833,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2385 112),Z6740,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3501,(R (R Z7290 u74 74) u123 123),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3828,(R Z7564 u123 123),(R u65 Z231 65)⟩,⟨(R Z1117 u54 54),Z5208,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1928,Z6121,Z1928,Z1928⟩,⟨(R u118 Z2764 118),(R Z6903 u74 74),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z348,Z4771,(R Z7799 u119 119),Z348⟩,⟨(R u89 Z1293 89),Z5422,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2071 112),Z6353,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3092 116),(R Z7040 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z652,Z4885,Z652,Z652⟩,⟨(R u89 Z1509 89),Z5685,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2295,(R Z6585 u119 119),Z2295,Z2295⟩,⟨Z3333,(R Z7193 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z930 u81 81),Z5069,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1654 96),Z5871,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6781,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,(R Z7419 u119 119),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38700 ok38700)
