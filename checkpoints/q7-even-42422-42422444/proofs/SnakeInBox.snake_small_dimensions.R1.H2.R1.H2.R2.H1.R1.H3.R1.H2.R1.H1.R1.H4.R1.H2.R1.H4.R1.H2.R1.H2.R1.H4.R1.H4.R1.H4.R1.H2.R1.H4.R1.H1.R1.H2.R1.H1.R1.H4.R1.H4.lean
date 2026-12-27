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
private def s13188 : Store4 := (node (node (node (node (node (lf 2113540) (lf 67624193450027) (lf 3211535) (lf 747672307484491784)) (node (lf 112711552966797) (lf 44535120453641) (lf 3408249) (lf 738667310205927436)) (node (lf 981871590655615114) (lf 14967038151) (lf 9372062982216054931510) (lf 891797393312530452)) (node (lf 163830319906859) (lf 1777825) (lf 141300532297748) (lf 747687706284572708))) (node (node (lf 1155205) (lf 12684992669) (lf 3359007) (lf 738665111182671880)) (node (lf 6420178585566483398790) (lf 113813212455051) (lf 9371783738148436525072) (lf 891789699818504204)) (node (lf 10671579279) (lf 1794139) (lf 9372081008709192351820) (lf 91267652698132)) (node (lf 12684992677) (lf 202318730371152) (lf 891802894830452772) (lf 90168141430820))) (node (node (lf 9740205143287027277828) (lf 1564857) (lf 3547567) (lf 891787500795248648)) (node (lf 46731190542357) (lf 1695823) (lf 9371657643955939688476) (lf 78070828662798)) (node (lf 3020234789) (lf 14832853197) (lf 9372081032898448162936) (lf 6125057707475405668378)) (node (lf 3288670225) (lf 1702429936633724986) (lf 891806193365336106) (lf 91267653058598))) (node (node (lf 11476787339) (lf 14228750536) (lf 3342675) (lf 747674506507747340)) (node (lf 1253401) (lf 14027448525) (lf 9150566932148176764958) (lf 747675611388231694)) (node (lf 100066833784966) (lf 14967038111) (lf 891801246301208588) (lf 891797394118197274)) (node (lf 1499303) (lf 3252619) (lf 5239505895649074839560) (lf 93466676609066)))) (node (node (node (lf 9262121092) (lf 103916399583387) (lf 3490065) (lf 74772293779464)) (node (lf 7527046286980976582788) (lf 1646791) (lf 3342715) (lf 6272640659568023879692)) (node (lf 15944730714125) (lf 8120901717) (lf 9371909862027747311674) (lf 84670582833172)) (node (lf 102266259734699) (lf 2031816) (lf 1157516374034399258) (lf 765702104525652004))) (node (node (lf 11208302727) (lf 4228309023) (lf 3227943) (lf 7305658325498614562824)) (node (lf 1187857) (lf 119860459298954) (lf 1143993478645940240) (lf 909804098462236684)) (node (lf 8191210140627843104910) (lf 50033349713947) (lf 9372081013107238862932) (lf 93466273333268)) (node (lf 25841409253391) (lf 68727597867093) (lf 1157518573862993958) (lf 765703201621360678))) (node (node (lf 110510650499207) (lf 1548449) (lf 3342663) (lf 74774575988744)) (node (lf 10182981059645553156100) (lf 12322848423588720590862) (lf 9297996768450533867548) (lf 7305604285601620901902)) (node (lf 98967590600869) (lf 16980353237) (lf 141296371138568) (lf 738675006787321882)) (node (lf 11879702673) (lf 69827243728991) (lf 93469293559850) (lf 7453376411968333201450))) (node (node (lf 13624500363) (lf 1630279) (lf 3440993) (lf 76971317035020)) (node (lf 972878685320454280) (lf 14027399313) (lf 9372080983420424912926) (lf 7453376396575170412558)) (node (lf 97318121824421) (lf 106390194915959185433296928) (lf 88520082243596) (lf 909811794909413402)) (node (lf 8120639513) (lf 3326211) (lf 6124949611188743929864) (lf 108859436449862)))) (node (node (node (lf 2483101701) (lf 8389107765) (lf 3408153) (lf 6125012661583527231496)) (node (lf 43433863553039) (lf 1777865) (lf 8043465042451602014224) (lf 747674512145039372)) (node (lf 8117414157133615939724) (lf 14564384969) (lf 9371927876426256826426) (lf 909817289648668692)) (node (lf 1417261) (lf 2064588) (lf 88521021472794) (lf 891802893958037540))) (node (node (lf 13355835527) (lf 12819292335) (lf 3244331) (lf 747672312853348360)) (node (lf 82208726765350394861289480) (lf 1679563) (lf 9371765728147973521432) (lf 76973733740556)) (node (lf 270361) (lf 122060556427418) (lf 1144031961552912470) (lf 108857154650132)) (node (lf 96218744414351) (lf 1684415537923154006) (lf 141298384912422) (lf 891803991187963942))) (node (node (lf 110512261243017) (lf 2105529) (lf 3244363) (lf 6051171644292049518604)) (node (lf 14429905049) (lf 14966972559) (lf 9371927859933582409756) (lf 738668409717555214)) (node (lf 1368103) (lf 6376087583) (lf 1157533965012746248) (lf 7305658335394219212826)) (node (lf 12483739828) (lf 1056881) (lf 93469293854762) (lf 909820588720734250))) (node (node (lf 9887652997286160605188) (lf 179226167328839) (lf 3285391) (lf 693631313932140556)) (node (lf 50031738724379) (lf 1744981) (lf 1144008871808729132) (lf 909805195557945358)) (node (lf 12416524455) (lf 2105567) (lf 765690004797399054) (lf 84670583570458)) (node (lf 12416622761) (lf 3482023) (lf 630578720125583368) (lf 111058862358602)))) (node (node (node (lf 9463472261) (lf 12685107357) (lf 3244315) (lf 6125057697579801018376)) (node (lf 96216999387275) (lf 181424653697099) (lf 6420178585559972954128) (lf 765688910251900940)) (node (lf 52228882915343) (lf 16711885013) (lf 9372062984415078187066) (lf 765703198936973332)) (node (lf 95119232770189) (lf 2080974) (lf 88521021767706) (lf 909817292467552292))) (node (node (lf 1122313) (lf 17114325151) (lf 3408193) (lf 765686708946944008)) (node (lf 7674638256168252850316) (lf 14027432077) (lf 1143997876692451352) (lf 747675606019375118)) (node (lf 1319065) (lf 6241869853) (lf 9372063002007264231514) (lf 111058593857556)) (node (lf 11745419407) (lf 69827377979483) (lf 91268123148326) (lf 909818391979180070))) (node (node (lf 10403029131) (lf 9445588753034933305504) (lf 3162451) (lf 639588120685297676)) (node (lf 117658348617862) (lf 5436448841) (lf 9150422816960100646942) (lf 7305658328797149446158)) (node (lf 100617059377319) (lf 14967070927) (lf 141296639574028) (lf 747682208726433818)) (node (lf 103366442524836) (lf 3162371) (lf 141300532674630) (lf 93466273660970))) (node (node (lf 112709673787531) (lf 113263121064070) (lf 3482023) (lf 6125057699778824273932)) (node (lf 102814874558603) (lf 1761367) (lf 9372080995515052818484) (lf 78073245368334)) (node (lf 11342749833) (lf 2105565) (lf 88520216461326) (lf 7453232293481722200100)) (node (lf 16711622825) (lf 3178765) (lf 6124958618387998687240) (lf 8188231762))))) (node (node (node (node (lf 1106053) (lf 67624193450011) (lf 3244303) (lf 765686706262409224)) (node (lf 7526974222789667537028) (lf 1477229061658452038) (lf 3449251) (lf 738667312487628812)) (node (lf 981886983952629915) (lf 122060287959238) (lf 9372080996614564446262) (lf 909811792090447892)) (node (lf 163831125213227) (lf 2105553) (lf 17247928340) (lf 7305676355290286866468))) (node (node (lf 1351813) (lf 16980091053) (lf 3408159) (lf 738665113598590984)) (node (lf 7600770206283894702214) (lf 120410416439435) (lf 8043735258429244735504) (lf 891789700221157388)) (node (lf 14966579355) (lf 51133398278219) (lf 1144027563506401358) (lf 891806189405683732)) (node (lf 11611185293) (lf 1657395039200477232) (lf 1157533966891794468) (lf 90167873273892))) (node (node (lf 9740205152083120300036) (lf 1564833) (lf 3211591) (lf 891787501197901832)) (node (lf 10182836931263069331460) (lf 44535523139655) (lf 9371765730346996776988) (lf 78073110364174)) (node (lf 2751766533) (lf 16980353243) (lf 88521021857818) (lf 6272631660065350516762)) (node (lf 7583703057) (lf 14020102025498824769596) (lf 1157533967294447658) (lf 91267384901670))) (node (node (lf 13624270987) (lf 13691846788) (lf 3318163) (lf 765688905285664780)) (node (lf 48929945329673) (lf 14027448521) (lf 9298140884738121613342) (lf 747675611656667150)) (node (lf 100067236438150) (lf 17114587343) (lf 1157533965281181708) (lf 891797396399898650)) (node (lf 8120639543) (lf 3260675) (lf 630578715964833800) (lf 909835981883523142)))) (node (node (node (lf 1089541) (lf 12819325099) (lf 3522833) (lf 74774575480840)) (node (lf 1171471) (lf 13490512009) (lf 3391869) (lf 7305658327697637818380)) (node (lf 85837127663781805736230924) (lf 8120901705) (lf 981886980865081402) (lf 747687700647411732)) (node (lf 95669055742090) (lf 2031784) (lf 765696601867165722) (lf 765702104794087460))) (node (node (lf 13355786375) (lf 4228243487) (lf 3309863) (lf 7453232278088559411208)) (node (lf 9346855575561) (lf 119860593516682) (lf 9372080975723843518480) (lf 909804098730672140)) (node (lf 1318945) (lf 67626072694811) (lf 981902374027870294) (lf 93466407550996)) (node (lf 97318524510375) (lf 68727597867061) (lf 891803996489564198) (lf 765703203903062054))) (node (node (lf 92919001325701) (lf 2105533) (lf 3457353) (lf 74774710485000)) (node (lf 12282224793) (lf 13893198023) (lf 9371783744745506291740) (lf 693632415725469710)) (node (lf 94569275629700) (lf 14832803997) (lf 1157516372826439688) (lf 738675009203240986)) (node (lf 11879686313) (lf 140754602934462) (lf 93467146076202) (lf 891806190211219498))) (node (node (lf 1155085) (lf 47834058006599) (lf 3473761) (lf 76973732954124)) (node (lf 1269787) (lf 185823237144659) (lf 9371765736944066543656) (lf 891790797048430606)) (node (lf 101716168335525) (lf 1827037) (lf 88520215658510) (lf 909811795043631130)) (node (lf 12416639157) (lf 3350935) (lf 6272523563778688778248) (lf 108859839103046)))) (node (node (node (lf 1409392645) (lf 8389107741) (lf 3424537) (lf 7305604282303086018568)) (node (lf 1215997190170869775) (lf 1646729) (lf 5829873768000938803216) (lf 7305676342096147333132)) (node (lf 990895282853224588) (lf 16711885015) (lf 1135009369001164858) (lf 90165456699412)) (node (lf 24741897609229) (lf 2064556) (lf 141297579606042) (lf 891802894092255268))) (node (node (lf 1368199) (lf 17114325175) (lf 3309867) (lf 747672313121783816)) (node (lf 82209907429036952849072140) (lf 13758980237) (lf 8043618169236979400728) (lf 76974002176012)) (node (lf 270353) (lf 999920078253801626) (lf 1135026961187209306) (lf 108859436351508)) (node (lf 11745452199) (lf 2039929) (lf 91270270599206) (lf 891803993469665318))) (node (node (lf 6198790635083801870468) (lf 1450145) (lf 3293515) (lf 6272532573176966791180)) (node (lf 14429905055) (lf 8191291231262545068174) (lf 1144000075715706908) (lf 738668411999256590)) (node (lf 161631296618535) (lf 6376054863) (lf 88519813513224) (lf 7453232287984164061210)) (node (lf 1482805) (lf 2105599) (lf 93466675986465) (lf 909820591002435626))) (node (node (lf 9887797112474236461060) (lf 113812943986823) (lf 3375473) (lf 693631316213841932)) (node (lf 50031738740763) (lf 48933972369429) (lf 9372080991117006307372) (lf 909805197839646734)) (node (lf 11342766217) (lf 1826977) (lf 891801246435426318) (lf 84670583586842)) (node (lf 12416622745) (lf 3547567) (lf 630578722541502472) (lf 111058594201674)))) (node (node (node (lf 11074084997) (lf 16980091067) (lf 3277083) (lf 6272631650169745866760)) (node (lf 96216999387271) (lf 181425459003467) (lf 7895990169053459496976) (lf 765688910654554124)) (node (lf 52231030431771) (lf 16711885001) (lf 9372080998813587701818) (lf 909818389160312852)) (node (lf 11611234469) (lf 2080942) (lf 88521021800474) (lf 909817292601770020))) (node (node (lf 22541666230281) (lf 516145) (lf 3473729) (lf 765686711362863112)) (node (lf 7674638256168252850312) (lf 1810637) (lf 9372080980121890029592) (lf 765690004797292558)) (node (lf 1319057) (lf 6241820749) (lf 9372081016405773746266) (lf 111058862293012)) (node (lf 7010555477762724118670) (lf 69827377979451) (lf 141298385240102) (lf 909818392113397798))) (node (node (lf 11476770955) (lf 14295867593) (lf 3195219) (lf 639588121087950860)) (node (lf 117659959279768) (lf 7583965257) (lf 9297996769550045495326) (lf 7453232281387094294542)) (node (lf 96218610196615) (lf 17114587355) (lf 725164211797442572) (lf 765696604551594010)) (node (lf 1499191) (lf 3195139) (lf 141300532691014) (lf 93466676314154))) (node (node (lf 112711552835723) (lf 117661167575174) (lf 3506545) (lf 6272631652368769122316)) (node (lf 102815008776331) (lf 48934106587207) (lf 9371846809433940754486) (lf 78073513803790)) (node (lf 12416524425) (lf 1810593) (lf 141296774627342) (lf 747687703600218148)) (node (lf 16711622809) (lf 3195149) (lf 7305550239107557474312) (lf 8188248180))))) (node (node (node (node (lf 1138821) (lf 67623924883483) (lf 3408145) (lf 891787497707831304)) (node (lf 7527046280383705464964) (lf 1477229061658451976) (lf 3187075) (lf 738667312621846540)) (node (lf 981886983952621706) (lf 8120901719) (lf 8043744288718243676218) (lf 84667898478612)) (node (lf 163831125229611) (lf 9445732885817342951584) (lf 738678859909857306) (lf 7453250307880231714852))) (node (node (lf 9597689991) (lf 4228341815) (lf 3522847) (lf 738665113867026440)) (node (lf 7600842263877932630150) (lf 119860593524939) (lf 9298140877041540218896) (lf 909804096046317580)) (node (lf 122606218076303) (lf 52232909905995) (lf 9372081009808703979598) (lf 909820588183601172)) (node (lf 6936768500368374268044) (lf 1657395039200477232) (lf 765703198936973345) (lf 90168141709348))) (node (node (lf 9740205152083657170948) (lf 2105535) (lf 3227975) (lf 909801897023062024)) (node (lf 10182981046451145187332) (lf 52232104534087) (lf 8043618171436002656284) (lf 78073244581902)) (node (lf 3020201989) (lf 14832853149) (lf 10805583988) (lf 7305649328194964455450)) (node (lf 11879702701) (lf 140754468700348) (lf 909820588183601185) (lf 91267653337126))) (node (node (lf 11476885643) (lf 14228717700) (lf 3375457) (lf 891789696731086860)) (node (lf 10330573028833030774804) (lf 14027448465) (lf 9371927861033094037534) (lf 7305676343195658960910)) (node (lf 1384489) (lf 17114587295) (lf 88520081948684) (lf 891797396802551834)) (node (lf 8120639541) (lf 3293443) (lf 5682227753418909384712) (lf 909835984165224518)))) (node (node (node (lf 872488965) (lf 12550758555) (lf 3178773) (lf 74774709698568)) (node (lf 25840603766799) (lf 13490512009) (lf 3416479) (lf 747674509460684812)) (node (lf 990879889489084556) (lf 8120901657) (lf 9150566947541339553850) (lf 765702099425329172)) (node (lf 102266125508746) (lf 1638568) (lf 765700457674129434) (lf 7453376408669798318116))) (node (node (lf 1171591) (lf 12819325103) (lf 3326247) (lf 747672310437429256)) (node (lf 26939175854093) (lf 1679437) (lf 5829873772398985314328) (lf 76973599244300)) (node (lf 270367) (lf 67626072629275) (lf 9298140915524447191126) (lf 93466675986452)) (node (lf 97318524510351) (lf 66528305913909) (lf 1157533967026012198) (lf 765703204305715238))) (node (node (lf 92919001391241) (lf 1515697) (lf 3539273) (lf 74774978920456)) (node (lf 14429708441) (lf 13893197967) (lf 9150566931048665137180) (lf 7305649321597894688782)) (node (lf 98967322140804) (lf 16980353229) (lf 765686706262515720) (lf 738675009471676442)) (node (lf 11879686289) (lf 2105473) (lf 93466273333281) (lf 891806192492920874))) (node (node (lf 24740957921293) (lf 179225630408775) (lf 3514795) (lf 6272586616372495335436)) (node (lf 32437673631771) (lf 185823505580115) (lf 1144006672785473576) (lf 891790799330131982)) (node (lf 92919941079177) (lf 1827033) (lf 141296773791758) (lf 84670180638746)) (node (lf 12416639129) (lf 3416479) (lf 7305541231908302716936) (lf 108859839381574)))) (node (node (node (lf 2483134469) (lf 12685107381) (lf 3490073) (lf 7453178234893030866952)) (node (lf 1216014782356914191) (lf 1663051) (lf 6420169578360718196752) (lf 7453250294686092181516)) (node (lf 1302559) (lf 14564384921) (lf 1144016568390123578) (lf 90167738400788)) (node (lf 97318390292645) (lf 1671340) (lf 88521021751322) (lf 891802894360690724))) (node (node (lf 1630343) (lf 12819226783) (lf 3326251) (lf 7305676339897124077576)) (node (lf 82209907429036952849072136) (lf 13758980237) (lf 9297996766251510611992) (lf 693632409685622798)) (node (lf 1319071) (lf 120960977551514) (lf 1144034160576168026) (lf 108859839004692)) (node (lf 105015105904783) (lf 13872528070710125068344) (lf 141298385207334) (lf 891803993872318502))) (node (node (lf 7379454313395251101828) (lf 2105521) (lf 3342667) (lf 7305550241306580729868)) (node (lf 14429905031) (lf 5436465229) (lf 9372080982320913285148) (lf 738668412133474318)) (node (lf 161631833489447) (lf 6376054815) (lf 88519813808136) (lf 747682206042079258)) (node (lf 64324987297813) (lf 2105597) (lf 108859436351521) (lf 909820591136653354))) (node (node (lf 9887797121270329483268) (lf 117661570236615) (lf 3408241) (lf 693631316348059660)) (node (lf 1270064574955225115) (lf 64327135158293) (lf 1144009971320356910) (lf 909805197973864462)) (node (lf 11879653541) (lf 1810649) (lf 1157533965415399438) (lf 6272640672762163413028)) (node (lf 16711622837) (lf 3178761) (lf 639585915219591176) (lf 111058862637130)))) (node (node (node (lf 1122437) (lf 12685058221) (lf 3293467) (lf 7305649318299359805448)) (node (lf 96217938911371) (lf 181425459019851) (lf 8043618164838932889616) (lf 7453376395475658784780)) (node (lf 10551960982613844549658) (lf 14564270233) (lf 1144024264971518024) (lf 91264968343572)) (node (lf 11611234445) (lf 1687726) (lf 765702099425329185) (lf 909817292870205476))) (node (node (lf 40133852274697) (lf 466993) (lf 3506497) (lf 765686711631298568)) (node (lf 7674638256168252833928) (lf 1679501) (lf 9150296715071022415900) (lf 891790796242714638)) (node (lf 1351717) (lf 8389369885) (lf 1144050653250650224) (lf 7785299988)) (node (lf 3288719377) (lf 68727731871803) (lf 891806189405683745) (lf 909818392381833254))) (node (node (lf 13624254603) (lf 13758963845) (lf 3227987) (lf 693631310173995020)) (node (lf 117659959230598) (lf 5436416017) (lf 9371783745845017919518) (lf 747675608972312590)) (node (lf 100067236446375) (lf 14967038159) (lf 1157516373094875148) (lf 765696606833295386)) (node (lf 12416639143) (lf 3219847) (lf 10805477458) (lf 93466408157226))) (node (node (lf 112711552868493) (lf 117661570228358) (lf 3211639) (lf 7305649320498383061004)) (node (lf 120407194820747) (lf 65426781003847) (lf 9371900852629469298742) (lf 78073513820174)) (node (lf 6789194545579406164104) (lf 1777873) (lf 88521021014036) (lf 747687705881919524)) (node (lf 1531963) (lf 3244301) (lf 639585921662042120) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 12685107371) (lf 3440913) (lf 909801896485748744)) (node (lf 7527046286980775231620) (lf 14564270279) (lf 3219847) (lf 738667312890281996)) (node (lf 1286173) (lf 5973385289) (lf 9298122885732774887482) (lf 84670314397716)) (node (lf 96218878664843) (lf 958501) (lf 747686059164614682) (lf 765702102109732900))) (node (node (lf 1122439) (lf 4228309039) (lf 3211559) (lf 6272640657369000624136)) (node (lf 7600842271574514024582) (lf 113263389532298) (lf 9371927853336512643088) (lf 909804098328018956)) (node (lf 14966579343) (lf 67626072694859) (lf 1144030862041284692) (lf 93463991631892)) (node (lf 1433647) (lf 8389599349) (lf 765703206922960934) (lf 90168141725732))) (node (node (lf 92918464454791) (lf 1548473) (lf 3293511) (lf 909801899304763400)) (node (lf 10182981059645553180693) (lf 43435743043599) (lf 9150422815860589019164) (lf 6051225688587089690638)) (node (lf 99517413531813) (lf 14832804045) (lf 1157502079175065608) (lf 7453223280784909303834)) (node (lf 11879702697) (lf 2089087) (lf 93463991631905) (lf 91267653353510))) (node (node (lf 13624369291) (lf 14228750468) (lf 3408225) (lf 909804095509004300)) (node (lf 10330573028833030774792) (lf 14027432081) (lf 1144001175227334686) (lf 765690007481827342)) (node (lf 22542605918217) (lf 778329) (lf 141296640081932) (lf 909811792627712026)) (node (lf 8120639529) (lf 3318163) (lf 6051162634893771505672) (lf 909835984567877702)))) (node (node (node (lf 1409359877) (lf 855787295844155546) (lf 3277077) (lf 74774978134024)) (node (lf 43432789811215) (lf 1712329) (lf 3383707) (lf 747674511742386188)) (node (lf 990895282853224602) (lf 14564384981) (lf 9298140900131284402234) (lf 891802890870751252)) (node (lf 102266259726474) (lf 16644636840) (lf 909815645750247450) (lf 891802891676336164))) (node (node (lf 11208351879) (lf 12819325087) (lf 3195179) (lf 747672312719130632)) (node (lf 26939175854089) (lf 51132458688525) (lf 8043492068447412797464) (lf 76974001897484)) (node (lf 270365) (lf 122060556427466) (lf 9371927891819419615318) (lf 909835981346619412)) (node (lf 11879702695) (lf 7852433461) (lf 91270270304294) (lf 7453376409769309945894))) (node (node (lf 110511187435657) (lf 1515681) (lf 3195211) (lf 639588114242846732)) (node (lf 14429659271) (lf 13893165199) (lf 9298140883638609985564) (lf 7453223274187839537166)) (node (lf 98967590576260) (lf 6376087639) (lf 891801246032773128) (lf 6272640667264605274138)) (node (lf 1532087) (lf 1056889) (lf 93466407551009) (lf 891806192895574058))) (node (node (lf 42333143965709) (lf 179226167279687) (lf 3539297) (lf 7305604284502109274124)) (node (lf 50029859676187) (lf 185823505596499) (lf 9372080988917983051816) (lf 891790799732785166)) (node (lf 11342766245) (lf 1827025) (lf 1157516373229092878) (lf 84670315135002)) (node (lf 16711622839) (lf 3449251) (lf 7453115184498247565320) (lf 111058459705418)))) (node (node (node (lf 2483200005) (lf 12685107373) (lf 3195163) (lf 693629117190586376)) (node (lf 1216014783430656015) (lf 50033081294923) (lf 8043483056850111528976) (lf 765688907970199564)) (node (lf 34636696870927) (lf 14564368585) (lf 9298276008120105762874) (lf 90167872618516)) (node (lf 11879686315) (lf 16913105068) (lf 141297579884570) (lf 909817290185850916))) (node (node (lf 13356032135) (lf 17114325167) (lf 3350935) (lf 7453250292487068925960)) (node (lf 82209907429036952849055752) (lf 1712333) (lf 9298140881439586730008) (lf 738668406630416398)) (node (lf 1319069) (lf 122060489179290) (lf 9298276025712291807322) (lf 111058459639828)) (node (lf 11745452175) (lf 140754200232120) (lf 91267652698145) (lf 909818389697478694))) (node (node (lf 9597722763) (lf 2105505) (lf 3457359) (lf 639588118403596300)) (node (lf 100066162573446) (lf 5436465169) (lf 8043618172535514284062) (lf 738668412401909774)) (node (lf 161631833538599) (lf 6375989279) (lf 725157614727577612) (lf 747682208323780634)) (node (lf 12416622757) (lf 2105593) (lf 108860309143622) (lf 909820591405088810))) (node (node (lf 95117487743115) (lf 963883583378350214) (lf 3457393) (lf 693631316616495116)) (node (lf 1270064576834273307) (lf 14765719765) (lf 1144013269855240244) (lf 78073110872078)) (node (lf 12416524453) (lf 1810641) (lf 88520216166414) (lf 7305658340891777351716)) (node (lf 12416524441) (lf 3211529) (lf 6051171642093026263048) (lf 111058862653514)))) (node (node (node (lf 11074117765) (lf 16980091061) (lf 3391773) (lf 7453223270889304653832)) (node (lf 113811198697611) (lf 120410416455883) (lf 9297996761853464100880) (lf 891789697536802828)) (node (lf 10551960982613844549646) (lf 16711884953) (lf 9372081006510169096264) (lf 91267250044948)) (node (lf 11879686309) (lf 17047339182) (lf 891802890870751265) (lf 90167872995364))) (node (node (lf 9740061028098951421956) (lf 96718788214909369626001440) (lf 3522881) (lf 7453376393276635529224)) (node (lf 29139004497941) (lf 14832738445) (lf 9297870667660967264284) (lf 909805195020632078)) (node (lf 29140078370853) (lf 14832853205) (lf 1144052852273938544) (lf 8187953172)) (node (lf 3288702993) (lf 69827243499579) (lf 891806195512819754) (lf 91267250405414))) (node (node (lf 10403045515) (lf 14295834757) (lf 3277139) (lf 738667307118788620)) (node (lf 117659959279750) (lf 7583965201) (lf 8043744273325080887326) (lf 747675611254013966)) (node (lf 95668787273862) (lf 17114587351) (lf 765688905285771276) (lf 7453376403172240179226)) (node (lf 12416639143) (lf 3227907) (lf 10805526644) (lf 93466676592682))) (node (node (lf 112711552835717) (lf 1646665) (lf 3252619) (lf 7453223273088327909388)) (node (lf 837756402579759242) (lf 14564384967) (lf 1144014369366868022) (lf 765696601867108372)) (node (lf 1400875) (lf 2105561) (lf 93461307203604) (lf 747687706016137252)) (node (lf 67624059232299) (lf 3293453) (lf 738665108095533064) (lf 67624059232299))))))
set_option maxRecDepth 524288 in
private def p13188 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf0a027c3d304ae09441bf80e9097202fc27b838304aa011c05e84a90a3a12c4027814700da13c203bc3d309160f5429f8213067a0f5c29e83cd07520f0a027c3d30706095412b8047017a12a41bf82510a8e00f407484b880930f4c097804707ae14f41c1825704aa104402484b9061a07a407380e50072030405e8527095200f428e804d84b608ba024c04707a60f5c1c1825704aa012425480bd009a013c1c7404987a60f5c29e80770a62012427b80ad0102079c05784ec81030f4c02484f700ee14c421c812f07aa0f4c29f8213079a02b411f846706fe095c128824b01d202bc040801b03b1020642a825704a20dfc07480a900aa0c241e983d70a7a0c141ea853f067a04bc1e6838306e20204273835504560da427a82d7045e148c04f82a105160b4a040c3d306e2095c0658081044a089c28a84f5013a03ea057c25704a20dfc074803910aa0f4c1eb853d060a119c20283d50a7e0cf409783cd00a2012c28e82dd06d20d3c05a83550a6a022c273884d01fa0022056c04707a60dfc12b8251038206fc0de84ed09e213d40e5818701d2012c184407787a610e41ea853f042604bc1eb853d079a033406880cf09ce02040f18229047e0f4c02484f707ae0dfc12b825101d201dc05684a9009a0e3a056c04707a607040df81bd09da13c427a804b0396061c004407787a6013c02884a9038213b2024c439084610441ea83d30a7e084c097804707ae14f41e6838304ae09540f28049097201dc1b383050a62033406884e7010208a411f811f011602e425480af07a608ec056811f019a139a057c3d307ae14f403b830b0a3a0c1429883670822012425c81e50872108c1ea853f042604bc02383cd019a03442738081045208fc08f81c1015e13b4028854680ef0f4c1eb853d03ca0f5429f83ab076901260f2812f061a02fc072404787aa0f4c29f83d70a7a01ac23b84b902620c340f4804909ee01dc1bc82570496043c0108047011901260248251049611d40ec408d80b2002203bc4d3067a02fc085844b01c90126023802100120f541e9825704aa091402d805700b201240dd884d09ea139c04684a900f201dc1cb404987aa0f4c29f837906e2092c122805b00ae016402e820f066615ec28a83bd0a69011e058802d07ae0e0c12b825501760124023838e8163009c058440787ae0e22058c02d016200d41c1800700060dc412a8251048a0fbc169884f0566056c0dd8085033205f21f7c3d3073102c61e984a9000e000c23b84b9026201ac276803b0382009c258841307de101c05b80b105ae022c2918841091d104e01d83d307ae14f40f4830d0262104c073448f87a60e0c12a8257017612a41b882d70a46120e11782b305a511de42a848307a6002402b805900ba11dc269848f07a6095c42684e706f20dc42cb80ef066614d2247c3d307aa14fc1eb853d06fe0de41d482f70a4d120e1bf825704a20064074447786f2095c1258476882b11b420a446580c600bc004410b8426042a108c3ab04211086210846488d3104c241846888e711cc210c48f084111f6243847c89630f5c1c7448d8526098a240c3f3081511de02c810e876b0f3424083b488eb0f5c0b7838a8897107c246841087e30fc423b43a588f2112a184c85500110b6e033800880f701ec004408187a60f5c28083d507220c24040423d83860b7c1d2421184220f0a040c3d507220e4c1e9837904ae092c412823d09860204089423d87a60f5c28084ff07aa140c1e6837f04ae094419e8213078613f4245823d03ce07a41f684eb096211d407483a500a20b6c27d482587a60f5c28083d50a060dfc1bc83a9104913f6109833d076a0f0c240848d09150c26184830b09fa096c27d485586fe095c128802701d1041602f810490a70bbc22fc00108be11c41f14485824204021fac48507e9214602f8008879f0c9c176422f87aa0e4207dc22f01f604a21a7c3cf060a0d3c1b4484f87a60e6a426c24506e204a207cc0f90011212e0d1814a9087110c137428785c60d64424828710860c5c1c24849867e0d04133429f853e0b4a423c1a902a50a1e17182870709211615882a8850f0a1c1694843853e099a420c273001120fe1f9846e907b0db4169479d8f420ca43ce441988fe10620e5c1cb043a051c0d245a9858e09b22d3c5a70b52096241dc05d0566020a200c401090e113a41cc29b08a3114422e48378806111241ac00f001a19aa201c47f08050f76136844307ba113c14c43e188060f842148152887708fc23b8479087509d61448274884f06a4213818090670cac415483183520612408c013103e00044088418902f015c40b43eb87d610d21f3c43307cb00041f383e490170a744058184885b0fac216482f885a09c41f58448905b121c200444787ae0e241c5827f02ca09b40a9844708c610aa415c2fd105309c417788278886121c22d445188fe1142412c2f709f9208e144827a90430084159826690370f5440d440d890a103240fc10901ed2076238845e9037066c1c9481985120e2240bc02100110326084801301910fe624283f8902b0a6c409c00108a2204623f83de901f012405d480d88a60a72405c43308a7118c229480984e2200c2274427885e0f742138152900f00b4004480580ae00940044803890e110a218c47f0861200624384268fff0f4c3fec1b30735) (ReplayFast.packedGroup 6 0x96220dc5930b220962209c3e7030105f61c18309055a116c131880302f9104617e826e881f05bc0af40e785ce039a205c2ad04cd0f7e1ef8454881309fc132437985120de2164c293059107be0f78226869f0b1c1a7826c880f0a2413143a583f2089a0bdc17b044d08fe1d2823e880b09fc13141df82e2077c0b043ff84fe09821fec29d07ef114417643f385ea0baa1f8c45105390fb600e805487d3117c17543e3852609921efc3eb03010f6e00e828b04c90f6601a88228593007413241578352055a142c2c9050a08fa1e9c313044d0f4613f82f104c90f360fe8830879706a40c043c582ca052a1e1c2c710120a621dbc26304ce09fc17883b584de0ec641382ea875b08ec22a82988757003c11d406f824201ba1d4c29d05f20e8e160827c87430ca413c827b05820be414e845106110e0e194883906110dfe0d3818086f30b0413c4371815600340f1825d00e90da60118266866700d419943678046053a1aac05f100d0d3e14c834984fe0ab41314111822208ba199c01f01190c2e1e383b086130ca41774305806a023216ec2c704e10b5e05f83f1047d0136098804c85430f441d040e58262039211dc43704750a7e231841c850b11e422b427388e2106a12fc471081d097623f83fc84b7121c1fb425788de0da211fc46b06d108f621e823e80030f64000423b87d20002117c3db00010476096811c816f0f5405b40e78276039a114c021107502be09980ae817b04ec05e40bb827602ea05cc13b0171043609b810c81d304e4074422787ae0eda094c135025108961e983ca84230f541e240f980b603e20f3c03b0b85079611f8369107e10fa0dfc121014504160908104821f017c08741b185fa0c9c414417d84fe09ba065c1e1019503f6019817c81f306740c640cf87c60002065c1b1005e058a01ec0ab012d00ee1e98399073606dc3ff80cb01fa0dfc1b88303007a08342dd803b019e08ba065c3d307360e640d382c1088e176440d83870b45012e19582ec807b0e0c1e9839906e20e6c0db82d300d20de419882a9055a095c42681a705821ffc1eb837f060607940ed803d00960e240e7825d056606340048191019603e42da84470bb503e607c81bf0b5903e60ab8447085616042b1846307fe03e20f2c0df10aa036a0dfc1bf0b75078e1ef800081fb16d42d682fd0b61012e01380470096036201dc3d507a603f401d85090772141a0ecc3270383204c14e41bf8b6220cc2c441bd865220aa07ec3d507a603f4282418787ca10aa0bec1e101bd056e000818508620f7a0a3c435078210dc244411f84e2044e0008443090e0f6a088c4871085043e0168121014d042e417815681fb14b41dd852e80770efc1de803a81f7008413140f9802601d2073c1cd0171033e170829e817f0f441d140b786920f1205ac1370225026e04d80f88163037c06d802703e603a2050c01d091901be01680a080db0da4210811e809b07a4186836908d20392023c027001100f61eb838a8077013404583d507a6011c1eb83cd04ae0e0c1bf837904aa094412580b70162015c02f811109aa04bc03680bd0956070c16f823d08f611b420480b5015e01bc290803b01d212ec01e80c10a3e096c294406d85260e2201dc04d016e02c402b85590b060f541e9837900be092c12b811109aa01841eb854107060dfc12a8251017a03a42a484ab097600ec01e806f00da13bc28f852109e6096c0e580ce816f0f541e983d70a82095c1c1837f06f20954128824b003a00840118113017a076407484d5095613e425d80bf0b0615241d6803d0a52097c28f40b1801200b4026c04d01130a24203404d87aa0f4c12b838306fe0de412a82510496039c05d84ab011203a408984bb09aa02c40608529009a101a058c5590a9202ac2b6408981620f541e9825706e2091404484e90252023e010808c81130f541e980fb00d60e0c12a825701ce02ec25583d70a82011c1bf837104a203a425d8021016e147c07e803b09de02242b6808f0906149207ec0e707a60f541c1825504ae02ec25580fb06fe011c1eb854100d6094407484bb016e147c010854901120e2a05bc30d05be070c099803d016e0a142058441089903ee058802104ae0de4125808d021d02261ea83d304a2092c26a80c1017e14a427c825b03b2051c04440e78526101a067c4f9075a14a2058c40707aa0f4c1c18371016212ac1f782c104e60b4c013884f0197069c05883d704aa0944122838b02b605f40dd80cb019e039c223854b01561572073c5510156158a067c003000e06641598084819715d4223856e816711b420440b184ae0e0c12a880e815f070c16f80b2815b00741458262813b027426884cb01e6130204ec09d09ba03bc288409f87e6109204ec0f101da1392040c28904f1013e102818280930a24132404787a60de412b824b008e012408984d280930f541e9853f067a0f5c29e83cd04a2092c02483ed0916013c10881d909ed01de0128076809f08bc1e983d50a7e0f5c29e821300920fb4245833d079a0f0c1d4852704b6013a03bc0610011013e02781790961013e02483ed083e0f541e9853f067a04bc02383d70a7a0e0c12b8255017a12a404083ab09ee013c085806d09e2051c25883d300920fb403b804d0a4d013e1e980770a4e0134027408187a601241f6848b07aa14fc109833d079a)) (q (ReplayFast.packedGroup 6 0x61c0ab421d833a08720f4c32907ee07a218ec23b10a611541d4430d85f2214a171c32903810b7e19487bc85af0cb414d403b881e05bc0a6803b02950a9e0c8837e84270f94109423985ea0bb211ac2c7038108c60978131018503260ea80c8844308840c6421b905a0252109c4330795084619481ae83ff06cc0b14171854e0d64198415d82e20572054c1b3015107a6194829a83cb0cfc1a382a88033006402341df865220520e2c03504f506be22f82ec80eb003403a41ad846a0a9a08cc2e10231021e02f8086811b0064046416d80ca10fa0acc2390359014e029816c82ab01940aa4051863a0142095c03303bd046617182628137081c04d40f3866e0dac19a40f1806606bc0b140ef86860842057c21b0421007e00f884a813b071c118815903750136124837b0422013404e80ef074e03c405781190a1903c61278381044d03be0578135026e0f7204ec04d04920dec10880af0702093c09a8137013a03c407984bf074e089c25e409d809a09241bd8211015e0e0412783ef074e089c077404d8bbe1514124837b042202bc1c08373049e04ec09a812b026e090c09c8225044e177404e832b08d2142c28684d7098a12cc24e804d0a1d070e17e832910a506260cd81888193032408dc40d0001046609a813708d502fe02e82a8815f04d409b8103015e02fc2c340af826a04dc08180af0b1a0dcc12182250ff9045e03081c4817f04d409b81030b3602fc2c78243049e09241298117064e106a08bc3730486089408b81a70735045e09a8137020602fc2c780af0b1a0dcc1218225022e16140cd818d000a052c0b281530856114c08c829c822f0dcc1218225022e04661608398822f04d409b8103015e163407c855b002a02fc0e0858e817f04d409b8103015e16340348844815f09241bd811b0422046409a81370206166c0578117077e0eec1c0824f017e089c29b40bf84920dec08d8211023204d409b81030b3602bc08b83bf02720eec25b81ff0402150c09581e90a66070c16f843b017d045e09a8137020616541c0824f044e045c1de83a70a71045e09a81370206150c09581390a7612ec26a84e90a820ce41a8830d022e14fa08cc135026e040c08d824906f6084408c851b0b2a0e04127822703c9046609a81370206166c08d859504920dec10880af0702093c2cc82270792084c1dc8118847b0b341554213826a04dc0818543025604e428784c9096a145c19c830d022e144a0f2c3a70a31046e1b982430449046628783a70a1902fe0e180be822f070c16f82d681cb017415a82a8815f04d409b81030b3604ec124837b015e084407240af826a04dc081859b0276092409c84970922127425383bb094a02dc05784a281cb03941de83b90941039624f83bf095503060bc814a81670ec413840af818215f2026c1c3061a07a4109804d0236046411e80b3082a0392026c213067a0b7c0e1830d03d2079412b8117090202bc084804c81df04d409b84d901de131a1f7c135026e0fba072c0af02120392235c4cd01da1382234c135026e0efc1dd83dc87df0fbc26d43a185120e821f9c2fd07e5113620c80f4838b06dc0c741a5844607140d24365851611320dac005090906b61b28224813706d40d68258810f067422580f9057a0084042809b010d119e00c880488470a241c643fb81ae036c01a8302868b096c11742e983da0582172c01f0346053a146c0ff068a02d2015c28d005609e210fc2c7023d03ee15980fa83430d14198419f8342067c12c41eb843e02da0f3c2cd054d02ee17480ba82db05b400d8029081e05340f3803b82c208c40f5803a817b0b9405e434d831600140a54245869a05320ccc19904890d8e0cd814a848b062c0c68423048908ce1b18232846b008c13382a9046a0c5c1ac833f05c60e121b0c3610251091600f8199048a0fec233814e87fb0c9c1fe4467842a071c12c41f1829e07c40a543fb8332007c12281f1029d06e601781b902c50f561a38384869b000c0b04217864e0bba054c18f042e062a052c0a90149014e09d81390052006c029426f826a04e41ea4155826a04dc10680fe80a705b402940e187260e5410f834d04210236013808c808b000c005880304b62004137804502aa0be407081db01b901d603a804304b60fea119c2330449118e15882a688af0c7c0fd80e8888f0af407d442380b6062c116818c857f0e7411b83988107021c04181cd0175087615f8394807700ec10e428780760a1a1c2c03b0709096601d8258832f065c0c543dd87ba138a1f7c0ef09910f7e15980a0837f017c0df43dd8a1e03b426743d7865a081440543d583c2035a042c05b01090956012885084a300a4004424b84fe0b1c1ee42458332007c0a541e7803605b40a54089855a0f7a01dc84f034e0f5c1ea8255049602241c4803b05260e4c1c88191057a069423a83ef058209140f385510846158a122c25504a2092c12284470b4e1574211854a87bf0f7c14c4147828e0612226c02b04f5112e0ce805b0315110e406843288830ab41788368887f08340c7443d801a08ea21cc00d07c910de02e82b5054d057e014815e886b018c00442358046098a094c2350251014602881f701d1044e089826c884b09fc1c64423801a104a210c0a70146107e0e480bc83070f9c0c143c583220f1210ec21d038a096220ec5670aca) (q (ReplayFast.packedGroup 6 0x15342bf800f00810256099812d012a20dc1384041826204cc117825b08120102066c023015b00cc01d40a3807e16f417e85ce80bb008c01d405780ba0d12026c02d102d00fe01a8823005615fc01f858b027e015a01fc04d01a615fc2a681210ae2028c2a6800f026204cc0e3822f0abe096c199803f02ce1672026c301009a00d4056808f0abe071c2b88355004605ac2ce40ad825a04c409784ad0b16174c19581a1095d013608d83d901a2033402682ff0482091c0f9820f03a10136180812f026604b400e828b015a0f6c026834705720b9c086849280af153401a800900ae0be40b985c504fa15c40e3805d0abd071e2a68035025a00341bc809882e704bc0968329077a0c2202bc035001204bc09680570abe05cc2b8827d02eb171419480f504e607220b9c00d026204cc0968099045e0b0412d827704fe010202bc12f026604b402b805d0ae2171419480f5082e20b41d18094814700d409881330b4a023c0b0855f02ca0034051413f8046008409f859c823700d4047855f0b9a04c4097857f00260bd408d80c482d715fc01a808f027f157c00a8131025e04cc11781e30002096c12e840d00e208c41a1813f05e200fc1ed854c82bf0bf4175414b82ea052a08cc1dd02d502e61be883c805305cc01440998156086c11740798636089a015c01d06ca0b24056802b061e0d1c1ae811904b1015617881e88053057c0148293003a028402a82e704a2026403c80b881cb039421b8359056a00841f1811904ce0c5c42482588087010c0a9418d80ca066c1b1818d0316053c0f881c704290c7e158813a825304a406f4091806a09e2021c0910085072600680ce8177072405d40b9839202e211bc237044906961c881a5072908b6002826683f3012440c8423000607e41e98822813f027c08e41b5836a0d520fdc31f03f6089a10ac215045a094a1a2c2b3035906161e08185078e069c1cf4335870e1be2170c3870fb90b6e189838885470af4133429f834e059c0088100850f064c00a841281ef10cc14f80f684131da43b683270ee10366016812101b10656104819484c70a3c131426f86ba098c170804c84cb004411d424b84ce0994156824a809b01341d8403b809a00ea0ccc04d0331026e026809a833f01340cf41ad809a06b2058c04d016109b6026828684b301341c24253809a096211ec063047907d601182df04ca0e3c18c81f5044d07ae0f58396824b017c0928420849f0b1c089424985fa0f0a0f6c0d903da03a2121c32710a508a600e802483cf0b1c14c41db85620e420c3c327053502be057839282af064c1b840c182ca109a00dc01b0181055619688148277018c0f3403d807a078a09cc01710a504d6176826d05e20ffa051c345007d0136051804d07020dcc09a8139039e0fea051c0a302aa0efa09bc3450085042e17881ae8203061c0a940ed8562028206dc2ad03bd035600a81930305028e051804d026a04dc124824301aa001c080820e81ab028c02681350272073c06b40a3827604d41bd80d5005a018c16680a2808f007402340d584de04d409c80d505f2036401a80db0b5e16cc17e85aa81b704e409a80d505f203640138035000e036c0ed826f06f603b40ab82290216174417e85be845315e417e857282af04ec09b8228821704e409a82f901b2009c01a80db03b6093c2aa85690216055a127c2fd02ae15842a7810b887210aa076c253048606ec09d81370b9215dc2a981a902ae10a4218810b030a08a4076410b826a04dc1e680fe81ab09bc06a810b049e002c19088530b91093e15180d481db093c09d8135026e092412982430aee107420d81a9015612540768498854704d409c800301ae076c00582a3066a15da151c00b07a9042e005832110a616ba06ac13907020dcc09a80d503b60fea06ac37b027604dc1148253048609bc0dd832101aa15dc2ab840b0ad503561bd80d507ce0b6c1df40d582720e041b9813507f60dec137832105820a8c0048047006a035420783ef021606a441485c887df04ec1f785be881f16bc41485aa8817004c42943f788160a6a1f7c5610a9e06a4055849a87cf001c23143e38562098a1f0c3e1012d0f7617e830887ab0c84429437b86e60dec19743c98526111a03fc443030101ee03f807a877f0dcc1bd8330848b0f9c0274025804a10d20b5c16b03ae09120f7c31b03dd0cf61dc875f067a1f8a1dcc37f0fd60cb43b0437f86520c9c3b241d580ba00220e9c025003a0022063c5cd03a6006c2bf859d05ea075406385ce83a7074c17883e283a717342e385cf06fe074c2bf80c7826204bc063840d08b20bac1f982f907710dfe1bf83bb877616721dec44d08b90eee1c385cc86970d2c17b43b986ca16f21a6c34d0e9a1d241938746869b1e74196832b0f2d0b7e011814c844308843e08755065a1eda110c22106560c9c3a9422185be1d620cac065044203fa0b4c169032906ae1058224832b06540d5834c85ff00d417f80e901ad02de1ca8391044602da1d8c26504c60c3c1ea403d880600f20ccc05b033109be019826e84fb00c421a416f859609f200fc16f003d0a9616082a48753069c1d3c2c107390dfe0bc801b02990d46030818c866f200c400826d066e054a1a1c12f0262031219fc2fd07d10cf619587e686730ca414e433782ca1092025c45f009507a615681e8866b) (ReplayFast.packedGroup 6 0xa7615881a4852f068c35b4253855a06960d28092840f069c04941f1858e0bfa059c2c705fa0be4059411387c6099c13f82f10476044c23081f082e7008415e80b704cd057e224846102bd0576166829c82530574129411f85fa08bc08f811108fa081a081c2c703b103a610a87f281af058c06b817301d20db418a8128812703740b14073864200041fc822f105a02ac01e8093052e0454039810702050a4611d846108aa0b3c1e74083802e004430240598042016422382bd01060a441a58266866302ac09b431d865a013a18dc0110c1d0c5e00a80170ccd0c4e00b80110c110c4617e87dc861f0b04174430d802a005c332412586b20492185c327074e0702027c193009d01e603c838c86130dac1ba830301bd098e131823a860f01543c64301903a05aa0dfc70f001e1872082c1bf021d02ee1068104810b008415e8447033a112c05d8084851b00340e04195865e0102082c065009a0484082819505190bae014862084ef0bac33f41c9839208ec40e827685ff0ff417cc2f104950bde163801d05d100f6006803c85db015402d42eb80261c42174c3ad0692044a172c2fd05620b92173c00d04290b961308005076d0b7600981a0847f1c5c3d3874b0d0a08fc16dc32b102109d61958146847f1e9c102874a808b002c02241bf883e06fa024c23b08c2115411f8003080e012415682f104e908fe144882301020be4160823e85b30c9c167c2f107ed09d617582f905320b0413a422785f20b0411d83e908aa089c14c409580160252166c401012d0b2e196820510210aee1968205103d08de1ce823707310ae60d383d680f301e41c5426f80221e0212cc661001a18020eec26f03ba004412c42b7856e17dc00b85f4856f004400786b6856b18cc0068690855720d42f980130c190a9e30c800f0e15084e00b80110c1904be343800d0c49040610983c5020104b616c812c81df0ac4077412d860e04ba036c12d00d9051616082ad0289061611d832d040a0f9424481c108660b040c24175857a111c133827f05e205d2152c3870e650a3e1ce82a70729020e22382bd0105086e00b80150c9d028e00880a283df01940234083851e020a0c0c2c703520cdc217844f0302086c14c409d813a07ba151c23b05431154224834e828b101c0018080828705140a1842685170e1c323405581420154164428384fe16a206dc21105e2036c133427d870e1bca13dc005041d09e634280130e2d09de224813484e305bc366426f83ba179c007865e84db19ec009870c84c719f4009870e826b0ac4422846306420b0409a4261908a118c19082c1105507c60f882ec82bf057c1e8841084bb0e1c3ec425b802a005c3314259802e178a0a0c2130282040205fc0fb00420acc21b826d017d09561c386f684a30e1c3f4418b80c206dc0c54247802a0702121c021054509060308806847f0a641758227855a0bc413041b983c206e2112c45f0471081e160827f040d00c601880808413117c1e7414785fa214a08ec28908be085c17c81c4808b0114117405b80b6089c3a5411b85fa090a079c2fd042d016e0a3811d01e6065c1c38771041208fc3b181b101ce0bf416082c30d960e6415f839d078e056411281a7036e046c02d875c847f00ac144861700220c340e241db8592076c050421585fa08520a3c147023b1d2407981970e9a0c9c06387450362039c17e82c30239031e2118819018e0e92113c3870edd05ee1c6817b0711080617e8226828f0e1c3b6411d8d8e0b043a6839d0732069c0db83c702b208dc3a1811b00b7051c29584df04020a84239811c8033016c00c42338d92184c233866e84370ab410d40dd873608cc1ce40d781ae0d8406e423d833e08c60708366844f008415e83b684470aec130421b83220e520f7c38d03de0e2a0f5c1eb033603820cbc19701a21dac0cb86150ed208643af870303461d9a10cc023041f00d404a4197841e1d1a04dc09b0416065a10ac3e907a20442004c0230011083e1c38768840f0e241cc83b3061507ee001800b063907e60cd835083ef01240edc2ad05e20a6c22883ce81df076c4228395044603ba0f6c36b06da0bda06fc1ed01bd0636011818c837f00b40df41f5803a0952027c109009d07ce3f582050ec1075601081d483e30c8415241eb83360d9a0f4c2b704c5078e1ca839d057e06dc0cf81a483bb004c00a800d0bfd07460b5881d047105be165839d073208dc165811b06b605bc00382aa82770a240694127844e07ec18980dc814f018c09d823d059a0d0408780a7024e0cc20e3c2fd05b906d61038252832f081c030819704a5068e00781a185fa0bd41f440e7858e06c2053c02d014d01f603e80e6823b0d5c08e4101835204020bac2fd076905ce0fb82e882d7004c067413f87e208e2099c329047102660068098824b0dbc09240d3859e034a064c013019104c615e81a305ca008c0f58266825f0cec11f828282370d741af8398821b0e1c3dc40f7870e1fca027c04f040a03da069c03104f103460bc829303e9031e1448389063207e204ac289012902d618882da8147005c301409584f609bc13c403f807e171a020c1b5020a086405a403f818e00fc01183ba807f1534097812d00820bc401f802d06aa205c004858b0abe018c0ba403f8ae200fc2de80a3012a0b0416385c5086e157c00683e88083)))) (q (q (ReplayFast.packedGroup 6 0x18d204bc7230f9e05943e6407980e601b410c87ca80e70344011820f00e601e403680230c7e1f94397800f012e0cf41aa81010dd101ce068807900da008c10780730e6a1814193809d0262199204ec02302a2003406d870106aa1af40d480ab026a0572039c1310046027432186a30fda003c04b83e506fe10cc1aa86ef03520f34039409d804601fc2f68641002604ac080845d0296106415d4079826201b403c80c70fc501e6036802300f2083c398407980da008c107869f00f21bac1aa8761077207cc4084079804601e2036c13100d901fe00783ab0412115416c406d813a01b439286950fa21f4c16e87d480db034404e802300fe01b406180c50dfe030430140c580260854067881d0266036c3ae40c38cda17ac060c12701b501b631c87d90e4e1a5c2e587db02c61d6c084816b065a0eac12f8273051a08d44088455018603d416282c304060b5c07182af00d901fe04e802301d6030403f872d01f21aec073872a80ff030404e8023018a1f7c34c807f01f9031604e80c1018a004c16e80cf103a04ac3f040c580461a6c03f83550ca5030604e802303d209a40a883550dce03c412581ed05a50276068809c8163063c356409d81ae0274058819702e6030439d8607065600340a387388183008c0628215029e1fda058c0d7004602c41aa86bf00f303040eb807903960382062c013018902c604e80d7004602c405cc6a7002603a2058c0230162004c16e810106aa1bd2058c5ef03461aa204ec0d70c8a1fc409f809d032e08140c181910461027606b8269004605441aa81e90de203c404e80c105a602e4091835d0161035e011815b02c206040c280d702fa1c2435a802d0e0e06c416080de830b008c0098215019e2074099817d0edd04ce099812b0ee506060b0815b0302182439f8705027e06120c7c76d05961fe20c0c0230026054417482c101e2056601680df873208dc0ac835f06da037a0b0c02302b606040b080fd06aa17d417386c481fb004c10a80cf103a03f41aa86f881fb03ac09580fc82c30604011816106aa1b020b0c15b0026008c0a882e9058203c4011835482b7008c0b0815b02fa19cc0c7865c82fb036c0be82fd0555063e2f281650ced056e2f886af0ce204fc10282e90752056a0b0c023030205840cf818f06aa193a0cfc3550cb1063e0c783550cb5063e193809706aa17820c0c02301ad05ce35286ab0d4e17bc333832b012d05961938096818b003c2f740c3818a0ebc06141638e4e004c34b416186aa195a033c0670225053e10282da8297184c1aa85fa827f003c0068668826b0b04078c39d057e03c412681ba825f018c089412b864e08e2028c457071201441c541298562101a093c00f001a198a089c2b1035903f63b983550df903e61aa86fe81ef082c0da40f1833e052c0dd40d7854210b41f580d7108d03be17e817c81af0f141e540c1829e0b7c0c880c0817f0c5c13b40b7801a0cc2059c25b04d902be3bd808f837200ca023c0470da2011c04786cd015e1b3c17286d4815f011c35b86d7011e1b3419386d505fa214c005801302ea1942047c0470dae09a413886cf00560adc08e4047811e011c063878e81530bd438b40978756118411c4093864e076a047c08f0126025c0158173025e012204bc08f01260c9c0fd832703ee101a049c08f008e05cc3c8879504c60c9c23082390e1d023e0238089018e1e3203fc1f10016040a023c03300fe0224023808f0f3606043c4408f808e023c0b9809304ee035a049c18101ce1e2a047c79703021e1a023c033008e01fe3c0877b0efe039c0448778808f022402387970f321e6c388817307e60c0433f4047858e011c05f879e808f05cc02382fd0165011e38986810026023c032816d008e069c31080ab00fd023e1a6823481130ac405b822d01dd01fe163809707c2100c0b2844505060e3203ac0f9033a0874057403380ea00cc36886d5018e1b3403f80290bed01fe03a82970da500ce03a80c700fe1e3c0448797058e1e8406e8787006607840b181a707ae016c04782eb0d0202ac04b882d089e094c14c407f818e01d403f87930152024c3cd82c7017f1e9c19387a3027e1c5a054c075018e01fc3c9874b01521e6c16387a70066078406e816305721e22054c07f00ea02a43c4803303aa08fa03fc0c700ea01fc0448029017e0bf4019808f03ba087c06bc71103421e6205fc0750f2a1e341938033011e1c3c3c881d10cf902ce10f800b0165024e03380ee80ff00a401981e101ad01d603a807f00520c4c15b80110016022410980b30515022605480be80ff01d403f825501ba02fc12e83870fde05cc01982c70d5a024c0d28193034e022203fc07501ba02fc03f833504fa0e1c37d81b105820e6411b815906be03f203fc07501ba02fc078811f02e603dc16383870d621fec0c983270066081c03f40f1817e0b841c380f0817f02fc0778007053903c63e980e70fbd02561178803019e20741588135000a044a03ac075012a004400b80290c09025601b809500eb01d406380f0815301a405440f1870e1bb203ac0c704a2031c014803303c204ac06e8161024e05941c380f10c821f941c4827f00ea0084047812880eb1f3435081a5032602ac15680748253036c02d40f1817e0a72054c1b30152063c10581cf01e204a206ec03303c207fa04ec09d01b9) (q (ReplayFast.packedGroup 6 0x1a44390801301c6001411d87c102be1f1a010c3df0c6601543908021009a011202ac0570f0100c604181be8057022c0234021804201943d64021811600c43da802100561a440608156806300c401e80908063005c0b787b5012a1f02015c02b0eb20084182402b80420114015863300ca0a2420380310f5a0ab4048815701f61a42010c045001600140018021003a008c34886330f021c8400083f90156019404087ad0582064c06a809900e207f408a8107021203fc3ac40318c6600443e08031008a00f417181df028a1ed2018c7c10022099422a8339058200c43da81c30f8d00f602a87c1058e16dc2dc800b0042007417181c1043e093c348863306460c9417d8099007a0a0412b822b013d015615187c10e42004c00786910c66023402a406580f61ed43e08069012201dc31980650eb20e8403c8003056a036a03dc7c100ca1d64034809100ee18cc3e381c3056a01e6010819904de036a034c7c100d2019403d807901c501ee41082b303ca01fa03cc0770c6601a434882b5039101de04d801d00ee011401587b501420ab40f384550e4208ec00980170d2201ec3c0405580aa1d62032c0650f82038404880c70f6a1f1c03c81d301420114156824880f31f043e3807d018e1ed415a8079006a1e02070c0e101c705bc3da40e18f82019406fc2610f8d01f61e4807c818b04c406240d98f1e01b43d840d7863e011a069c047010a1e0a064c0c90fb1033e3da80cf02621ddc00887b101ca024412182f10411033e1e48628819700d43bb40c584b2003c00985e880bb00bc02e40498122013c3e44041843202c400a804100920242020c019070e02b43ba4035870e006600c877d008200d43d980190efa008c098868f001a1f1404480910f7e036c3ab83550f86039c02240798046085201ac02b0c5e00643be81310d1e00340b780910f7e04743e240198f7e02d4317801100321eac01a8045063e024403c87c4806b02d43178011006a02440b780950f6500d611d84490f86031c01a409b81360282056c0230251026e1588090808303443174035838e1eca00cc7c5006a1ecc3df80190efa02b4048802b023a0044317403584d200d43ab87c5015a02443df81ef0f86039c0208044806b026c01a87b2813700643be809b0c5e00443df80ad0122070c3e140c1855a101a04dc7bf00321df438f8017013600ac3d94035815a02443df80350741026e00e80c10482011200cc01904321eca00cc71f0f7e026c02280c10026003c34780190c5d0306056809102061f12056c7bf00d2118c422816f05820c843e1882b0f6502a61c380ae812304343bc809104321eba048c7b90e361edc068862b03461eea022c033008a17e41c380c0808b1b7435c86e1008a068c36c404584f6011436d81130151011614486dd0d720bd404882c107fa1b8a019c0ad0dee00cc36f80470d86005c06280cb0dda08ec22a84610df6024c0ec8217079e061c2fe826b05e20ab40b3804504cd032e06280470d86005c37d811d0ded031604486f28187044c003805c815b01b401180ad0dbd03060688046817b046405e816901ed02f60d9818880df017c05e81cd00dd02f608780bd00dd02fe0658032816b0b241498389063205ea058c08f0ee9029e0158289014e02c405a816f0fea0a243fc81c5044e024205ac289070e029a058c0170635029e03680d3008d01060268040810f013c3ed4085836e029a03fc171055101f60438084809f031c044806d009e011c03e807f016202d439740b180da011c03f80b1004201b402380bf0e62050c1e480db00b21c0205fc06d008e02d600b814081630c340a0407f8dd21bac058865500421af4377807f012617ea058c6bd00da011c00b80b081530e1c023407d809e01b4023807d013a01b402383870df501f6036804700fa02760a1814080fb01f4010806d008e0e1c37b81750df101f6036804704360e1c37c86f702361bca03cc1d904760f941608455086601e4147405180da016a027c051009a0c7c045807d013a07d4054833d009e1cbc02a8700809f01b405a805b009e01543f340b580721a7402a82328153007405480b5002a085439c80550e0d02d6333866b01de1972054c06d002e08ec0af80a90326016c12280db0fed02a635480db0ce9027603e809d00da077405480b1850e0e1c0d387ed06161f92054c06d03ba1a7435181d90582056204ec07d00da077411d8461070e02740c9804100b609143fa83dd0ff5027635386b101e61aca04bc327012d01f604e81f500f90276020807d870e1cf405887ee808300b4090804080a30134028404186120104092832e80a30c7c036805103ea016c05a806d00b600741a6807d060e01b404e8147015206ba04ec06d017e03bc13c405180da014404e806d00a2030c0ee80c0818701b43d187170c461e6c0b287a680a300b403680b500a2016a060c2fd07d2044442982f104fe0c841a68223008102d603687130f2e1a0416587a0813b1e44387878d0f2a059430e407d80da1c543d2879905961a0a013c0690225006e149817900360284013807d07d901ee00d80a1004e01ea036c1eb00d9026e0cd81f90136075c0bb814880db022403640978656065a03cc2ad030d014602880df01b20b4405a830280e7075c0bb814c80db01cc03c806d04321f2203cc21900f201cc036809701a2) (ReplayFast.packedGroup 5 0xa40128015052100ce01880890f9100a601880330f9600a43e7832700921c8c00b810b048500ce02780328093007c02680468067007c04780ce8053007c047803101120122012c0310d26007c047804f0d15007e00f806d00521a2c34f80250d3a014c2f686a10d460594332402980da03340688629001a1ec40128091002608ec230845500e1007e036801f019d0096061806d004a019c3a84025852a009403680c30f6218a406782b10d160da400682f10096004a012c031005200740198025009100ce014801b008e028401882b10f92024404e86e880630154010806d02fe00cc023802b0b3e1684069878d0f2a1c3c0308117064e074c106803100b6077c108885305c60cec16a82f306a60a12019c2a500420e1c00b8055011201d43f687e50bae175405a86a100a20c9c320803302ce10f414680b7035e214c22a8353025a0a6a02ac02102a2094406c402780ba034402e8055004e023c048806b03ea0bb202ec02700ba023c03d405d80d6009c02a805d0c620244314802300e600b417e8009102e017c30881bd07060b0415681e280d7009c02a806b037218b2035c1f508ce0344010808f015e016c04887a90d1a004c18e871c804f0154036804f0016009c31c87870fa2119c03280870d2e07d400e806900b60554156826705e20322013c00b00da009c31083870c91014608b81b7073a0e6c16881aa8017015403b806b001601840e9806d0516187a005c05500ee01ac03c800b01760142005c2fd0652070c17783830016116c1568803080a104203cc05500ee01ac03081d300da18741c3864080d7013c0358467040218d2035c04f00da01ac31a861b0c7a18dc17e83270272180a035c04f00ca01b40a8806b00921f5c0fa827500b501ae027806500d6024c3e7406b809e05440e181f500d501de027806d00aa01dc23381d3000a018402f87d500b6019406d407780da188c1c3864a80ab018c03c8055009e074c042807704c218e202ac22900aa04bc03dc0350c3101e603c82290c62015602a808e80f3013c11480850c7501de042863480e30f3c220818680d301a4037c0cd011d01ae028874e80d31c64036870d070e1ca2032c06d0165015e007871880ab008c232403d808e0e1c019402780c2074a010c021017a02fc010c019004207ac0544021804e00d40f580470e82045c0c581fd00420244194819d0cf220443854027804e00d40c6806b008e07d40db806f0315009e01a818d00ea19e2010c0dd004e00d40428046802700d43c080230026083c3da4013806a1e04009809101a21f04011803d008a01341aa82b501b61d62009c01301c6037c3e040138042))) (q (ReplayFast.packedGroup 4 0x14004863900061e1c03687a9004600ec0038037005e04c408980010dce1a5c3e8800d0545002600280030f0e01b402987a8800b01bc0018009011600ac00d806d0046189c005809102621a24002800d05460002005c009000600ac045800b012a02b4000400b80da006c02b86268013000c00480b1008e04ec38680010f161e24005800f00321e140d881c3058200543a140198006035a004c06d0046011400c80d10c4e00b4004881710a2018c344822100d200341124003803e05bc09e808f006a000c032825d003e029c08e83870fa5007e09e808f006a000412e800300ca007c39687e103421f7a00fc025027a023c01a800104ba000c03280290faa007c19f4029827a023c01a800104ba000c032832710a60e1c1884025827a023c01a800104ba000c03280948007111c001804d01ca090c178844704fe00a4012829300b100a614980a2804b04f402d8025042206bc04b87d6804b1b9c12787d0803f1c9417a87d2802b07d4026810506ee0dbc0ca400580420102001c2890003007c04780cb0002007c018804f0f0500060278029004a005401887cb007e1f3c2e08033064e1c8c02480050006007431a8139048e08ec1f28001035e059c1a982c108aa10ac1fa8153030e069c0968043026e02943724049806600c43e787cb064e) (q (ReplayFast.packedGroup 3 0x140638000800b001c0688004800f09a402380050072009a002c00300de013c00382a70006013c0024007800e000c037804f00460224039823d01220c3c15f40078006013c03780af0efe0bf406b809110a60c9c009400580de0312001c0c7000600140008007001200840368047070e002c04486470fde00741e480b880171cdc076860a8013001c001800500020084036803d008e0e1c004801705ee192432580e70c9900261c380b50c15001e00180050002001c14a802100da011c0088387007a002402d829f02d9002616382e3046a0cb43fc400780020224010806d008e0e1c00887ef023e1fca002c0510007) (ReplayFast.packedGroup 0 0x1009e000a000c06f006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13188 : (runProg 6 (evenMask 217) (s13188,get4 s13188 0) p13188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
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
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s13188 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z1481,Z3384,(R Z6751 u74 74)⟩,⟨Z293,Z1825,Z3859,(R Z6952 u105 105)⟩,⟨(R Z666 u73 73),(R u75 Z2233 75),Z5706,(R Z7193 u74 74)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2483 112),(R Z6200 u74 74),(R Z7500 u125 125)⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R u96 Z1559 96),Z3460,(R Z6799 u105 105)⟩,⟨Z347,Z1901,Z4858,(R Z7006 u122 122)⟩,⟨(R u75 Z761 75),Z2295,Z5816,(R (R Z7226 u74 74) u125 125)⟩,⟨(R u118 Z1139 118),(R (R (R Z2861 u52 52) u54 54) u55 55),Z6367,(R (R Z7551 u105 105) u125 125)⟩⟩,⟨⟨(R Z163 u3 3),(R u96 Z1644 96),Z3620,(R Z6853 u122 122)⟩,⟨Z472,Z1977,Z5072,(R (R Z7046 u74 74) u105 105)⟩,⟨(R u50 Z896 50),(R u112 Z2376 112),Z5872,Z7398⟩,⟨(R u32 Z1218 32),(R (R Z3131 u53 53) u57 57),Z6459,(R (R Z7617 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3706,(R Z6904 u74 74)⟩,⟨Z565,(R u112 Z2058 112),Z5304,(R Z7105 u123 123)⟩,⟨(R (R Z986 u81 81) u115 115),(R u112 Z2434 112),Z6066,(R Z7454 u105 105)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z3322,Z6713,(R (R Z7687 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z1500,Z3397,(R (R Z6757 u74 74) u105 105)⟩,⟨Z299,(R u116 (R u98 Z1847 98) 116),Z3872,Z6959⟩,⟨Z676,(R u48 Z2254 48),Z5742,(R (R Z7201 u74 74) u125 125)⟩,⟨(R (R Z1090 u81 81) u117 117),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z6300,(R Z7510 u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1578 32),Z3501,Z6809⟩,⟨Z353,(R (R Z1922 u97 97) u117 117),(R Z4900 u120 120),(R Z7014 u123 123)⟩,⟨Z774,Z2313,Z5852,(R (R Z7235 u74 74) u122 122)⟩,⟨Z1160,Z2958,Z6404,(R Z7571 u105 105)⟩⟩,⟨⟨Z174,(R u96 Z1650 96),Z3651,(R (R Z6866 u105 105) u122 122)⟩,⟨(R Z484 u9 9),(R Z2002 u55 55),Z5146,Z7073⟩,⟨(R (R Z931 u81 81) u114 114),(R u112 Z2386 112),(R Z5964 u74 74),(R Z7404 u105 105)⟩,⟨(R u96 Z1235 96),Z3223,(R Z6466 u105 105),Z7652⟩⟩,⟨⟨(R u65 Z239 65),Z1765,Z3760,(R (R Z6910 u74 74) u105 105)⟩,⟨(R Z617 u74 74),(R u112 Z2074 112),Z5312,Z7137⟩,⟨Z1016,(R u48 Z2471 48),(R Z6094 u123 123),(R Z7465 u122 122)⟩,⟨(R u32 Z1432 32),Z3327,Z6718,(R (R Z7779 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1532 32),Z3433,Z6780⟩,⟨Z310,(R u116 (R u98 Z1858 98) 116),Z4746,(R Z6970 u125 125)⟩,⟨Z721,(R u112 Z2273 112),Z5746,(R Z7207 u74 74)⟩,⟨Z1095,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R Z6322 u105 105),(R Z7536 u122 122)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1603 96),Z3521,(R Z6816 u123 123)⟩,⟨Z374,(R u118 (R u98 Z1956 98) 118),Z5001,(R (R Z7034 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2344 u105 105) u125 125),(R Z5859 u120 120),(R (R Z7258 u74 74) u105 105)⟩,⟨Z1186,(R (R Z3020 u51 51) u57 57),(R Z6424 u105 105),(R Z7598 u105 105)⟩⟩,⟨⟨Z187,(R u96 Z1654 96),Z3665,Z6887⟩,⟨(R u75 Z548 75),(R u119 Z2023 119),Z5186,(R Z7088 u105 105)⟩,⟨Z936,(R u48 Z2405 48),Z5996,Z7414⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u48 (R u32 Z3284 32) 48),(R Z6486 u123 123),(R Z7660 u105 105)⟩⟩,⟨⟨(R Z268 u5 5),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3823,(R Z6939 u105 105)⟩,⟨Z628,Z2136,(R Z5505 u120 120),(R Z7145 u105 105)⟩,⟨(R u116 Z1024 116),(R u112 Z2475 112),Z6121,(R (R Z7487 u122 122) u125 125)⟩,⟨(R u96 Z1450 96),Z3335,(R Z6724 u105 105),(R (R Z7802 u105 105) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1548 96),Z3445,Z6793⟩,⟨Z329,(R (R (R Z1894 u5 5) u33 33) u53 53),Z4770,(R Z6979 u122 122)⟩,⟨Z739,(R u112 Z2280 112),Z5751,(R Z7215 u74 74)⟩,⟨Z1127,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R Z6342 u123 123),(R Z7543 u122 122)⟩⟩,⟨⟨Z141,(R u96 Z1608 96),Z3615,(R Z6822 u105 105)⟩,⟨Z403,(R u98 Z1963 98),(R Z5053 u120 120),(R Z7040 u74 74)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2352 48),Z5867,(R (R Z7270 u74 74) u123 123)⟩,⟨(R u119 Z1193 119),Z3108,(R Z6447 u125 125),(R Z7609 u122 122)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1658 96),Z3697,(R Z6898 u122 122)⟩,⟨(R u75 (R Z560 u73 73) 75),(R u48 Z2041 48),Z5265,Z7098⟩,⟨Z967,(R u112 Z2429 112),(R Z6036 u74 74),(R Z7422 u125 125)⟩,⟨(R (R Z1359 u74 74) u122 122),Z3317,(R Z6592 u122 122),(R (R Z7670 u105 105) u122 122)⟩⟩,⟨⟨Z277,(R (R Z1814 u97 97) u115 115),Z3830,Z6946⟩,⟨Z652,Z2189,Z5652,(R (R Z7170 u122 122) u123 123)⟩,⟨(R u116 Z1031 116),(R u112 Z2479 112),(R Z6162 u123 123),Z7493⟩,⟨(R u96 Z1457 96),Z3372,Z6735,(R (R (R Z7831 u105 105) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1482,Z3385,(R Z6752 u74 74)⟩,⟨Z295,(R (R Z1839 u34 34) u52 52),Z3861,(R Z6956 u122 122)⟩,⟨(R Z667 u73 73),(R (R Z2236 u105 105) u123 123),Z5707,(R Z7194 u74 74)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2484 112),(R (R Z6224 u74 74) u122 122),Z7503⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u96 Z1560 96),Z3462,(R Z6804 u123 123)⟩,⟨Z348,Z1912,Z4884,(R Z7008 u125 125)⟩,⟨(R u75 Z763 75),Z2300,(R Z5834 u120 120),(R Z7229 u74 74)⟩,⟨(R u118 Z1140 118),(R (R Z2865 u52 52) u55 55),Z6368,(R (R Z7564 u122 122) u123 123)⟩⟩,⟨⟨(R Z164 u3 3),(R u96 Z1646 96),Z3644,(R Z6855 u125 125)⟩,⟨(R Z480 u9 9),Z1978,Z5137,(R (R Z7050 u74 74) u122 122)⟩,⟨(R u50 Z899 50),(R u112 Z2377 112),Z5895,Z7399⟩,⟨(R u32 Z1221 32),(R Z3184 u54 54),Z6460,(R (R Z7630 u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u98 (R Z1761 u97 97) 98) u114 114),Z3756,(R Z6905 u74 74)⟩,⟨Z580,(R u112 Z2061 112),Z5305,(R Z7106 u125 125)⟩,⟨(R (R Z988 u81 81) u115 115),(R u112 Z2435 112),Z6068,(R Z7458 u122 122)⟩,⟨(R u32 Z1420 32),Z3323,(R Z6714 u74 74),(R Z7769 u105 105)⟩⟩⟩,⟨⟨⟨Z35,(R u89 Z1503 89),Z3399,(R (R Z6761 u74 74) u122 122)⟩,⟨Z300,(R u98 Z1848 98),Z3874,Z6962⟩,⟨Z697,(R u48 Z2259 48),(R Z5743 u120 120),(R Z7202 u74 74)⟩,⟨(R (R Z1091 u81 81) u117 117),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z6301,(R Z7511 u125 125)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1580 32),Z3505,Z6810⟩,⟨Z354,(R (R Z1923 u97 97) u117 117),Z4903,(R Z7015 u125 125)⟩,⟨Z777,Z2314,(R Z5853 u120 120),(R (R Z7236 u74 74) u123 123)⟩,⟨Z1175,Z2959,Z6414,(R Z7575 u122 122)⟩⟩,⟨⟨Z181,(R u96 Z1651 96),Z3656,(R (R Z6881 u122 122) u123 123)⟩,⟨(R u75 Z544 75),(R u119 Z2015 119),Z5147,(R Z7079 u122 122)⟩,⟨(R (R Z932 u81 81) u114 114),(R u112 Z2387 112),Z5980,(R Z7409 u123 123)⟩,⟨(R u96 Z1238 96),(R (R Z3260 u123 123) u125 125),(R Z6467 u105 105),(R Z7653 u105 105)⟩⟩,⟨⟨Z247,Z1770,Z3761,(R (R Z6915 u74 74) u123 123)⟩,⟨Z618,(R (R (R Z2107 u9 9) u33 33) u57 57),Z5362,(R Z7138 u105 105)⟩,⟨Z1017,(R u112 Z2472 112),(R Z6102 u74 74),(R Z7466 u123 123)⟩,⟨(R u96 Z1440 96),Z3328,Z6719,(R (R Z7781 u105 105) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u32 Z1535 32),Z3434,Z6784⟩,⟨(R (R Z321 u3 3) u5 5),(R u116 (R u98 Z1860 98) 116),Z4751,Z6973⟩,⟨(R Z723 u74 74),(R u112 Z2274 112),(R Z5748 u120 120),(R (R Z7208 u74 74) u105 105)⟩,⟨Z1101,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R Z6324 u105 105),(R Z7537 u123 123)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u96 Z1605 96),Z3524,(R Z6817 u125 125)⟩,⟨Z377,(R u98 Z1957 98),Z5007,(R (R Z7035 u122 122) u125 125)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z2345 u125 125),(R Z5864 u120 120),(R (R Z7262 u74 74) u122 122)⟩,⟨(R u119 Z1187 119),Z3052,(R Z6442 u123 123),(R Z7602 u122 122)⟩⟩,⟨⟨Z188,(R u96 Z1655 96),Z3668,Z6889⟩,⟨(R u75 Z557 75),Z2025,(R Z5189 u120 120),(R Z7092 u122 122)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2406 48),(R Z6002 u105 105),Z7415⟩,⟨Z1307,(R u112 (R u96 Z3300 96) 112),(R Z6489 u125 125),(R Z7664 u122 122)⟩⟩,⟨⟨(R Z269 u5 5),Z1798,Z3826,(R Z6943 u122 122)⟩,⟨Z634,Z2140,Z5508,(R Z7149 u122 122)⟩,⟨(R u116 Z1025 116),(R u112 Z2476 112),Z6134,(R (R Z7488 u123 123) u125 125)⟩,⟨(R u96 Z1451 96),Z3339,(R Z6729 u123 123),(R (R Z7815 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1549 96),Z3446,Z6794⟩,⟨Z332,(R (R (R Z1896 u5 5) u33 33) u53 53),Z4820,(R Z6981 u125 125)⟩,⟨Z740,(R u112 Z2285 112),Z5752,(R Z7219 u74 74)⟩,⟨(R u118 Z1128 118),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R Z6346 u125 125),(R Z7544 u123 123)⟩⟩,⟨⟨Z158,(R u32 Z1629 32),Z3617,(R Z6827 u123 123)⟩,⟨Z404,(R u118 (R u98 Z1967 98) 118),Z5056,(R Z7041 u74 74)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2359 48),Z5868,(R (R Z7271 u74 74) u125 125)⟩,⟨Z1195,Z3109,(R Z6448 u125 125),(R Z7610 u123 123)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1749 98),Z3699,(R Z6900 u125 125)⟩,⟨(R u75 (R Z561 u73 73) 75),(R u48 Z2047 48),Z5266,Z7099⟩,⟨Z968,(R u112 Z2430 112),Z6042,(R Z7427 u105 105)⟩,⟨Z1360,Z3319,(R Z6596 u123 123),(R (R Z7672 u105 105) u125 125)⟩⟩,⟨⟨Z283,(R (R Z1815 u97 97) u115 115),Z3831,Z6947⟩,⟨Z658,Z2191,Z5671,(R (R Z7171 u122 122) u125 125)⟩,⟨(R u116 Z1035 116),(R u112 Z2480 112),(R Z6168 u125 125),(R Z7494 u105 105)⟩,⟨(R u96 Z1458 96),Z3373,Z6739,(R (R (R Z7852 u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1486,Z3393,(R Z6755 u74 74)⟩,⟨Z296,(R (R Z1844 u34 34) u52 52),Z3866,(R Z6957 u123 123)⟩,⟨(R Z670 u73 73),(R u48 Z2248 48),Z5738,(R (R Z7195 u74 74) u105 105)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2487 112),Z6294,Z7504⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1573 32),Z3467,(R Z6805 u125 125)⟩,⟨Z349,(R (R Z1918 u97 97) u117 117),Z4896,(R Z7009 u105 105)⟩,⟨Z765,Z2306,Z5837,(R Z7230 u74 74)⟩,⟨Z1142,(R (R Z2866 u52 52) u54 54),Z6401,(R (R Z7565 u122 122) u125 125)⟩⟩,⟨⟨(R Z165 u3 3),(R u96 Z1647 96),Z3645,(R Z6856 u105 105)⟩,⟨(R Z481 u9 9),Z1988,Z5143,(R (R Z7051 u74 74) u123 123)⟩,⟨(R u50 Z902 50),(R u112 Z2378 112),(R Z5943 u122 122),Z7402⟩,⟨(R u96 Z1229 96),(R (R Z3207 u122 122) u125 125),Z6461,(R (R Z7631 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u98 (R Z1762 u97 97) 98) u114 114),Z3758,(R Z6908 u74 74)⟩,⟨(R Z588 u11 11),(R u112 Z2065 112),Z5306,Z7109⟩,⟨Z989,(R u112 Z2437 112),(R Z6074 u105 105),(R Z7460 u125 125)⟩,⟨(R u32 Z1426 32),Z3325,Z6716,(R Z7773 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u89 Z1509 89),Z3412,(R (R Z6762 u74 74) u123 123)⟩,⟨Z308,(R u116 Z1854 116),Z3875,(R Z6964 u105 105)⟩,⟨(R Z719 u74 74),(R u48 Z2261 48),Z5744,(R Z7203 u74 74)⟩,⟨(R (R Z1093 u81 81) u117 117),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z6302,Z7531⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R u96 Z1600 96),Z3506,(R Z6811 u105 105)⟩,⟨Z356,Z1924,Z4904,(R (R Z7019 u105 105) u122 122)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2315,Z5855,(R (R Z7237 u74 74) u125 125)⟩,⟨Z1177,Z2962,Z6416,(R Z7577 u125 125)⟩⟩,⟨⟨Z184,(R u96 Z1652 96),Z3660,(R (R Z6882 u122 122) u125 125)⟩,⟨(R u75 Z545 75),(R u119 Z2019 119),Z5184,Z7086⟩,⟨(R (R Z933 u81 81) u114 114),(R u112 Z2388 112),Z5981,(R Z7410 u125 125)⟩,⟨(R u96 Z1241 96),Z3264,(R Z6481 u122 122),(R Z7657 u122 122)⟩⟩,⟨⟨Z261,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3763,Z6934⟩,⟨Z621,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5414 u120 120),(R Z7142 u122 122)⟩,⟨Z1018,(R u112 Z2473 112),(R Z6104 u74 74),(R (R Z7471 u105 105) u122 122)⟩,⟨(R u96 Z1445 96),Z3331,Z6722,(R (R Z7795 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1546 96),Z3437,Z6785⟩,⟨(R (R Z322 u3 3) u5 5),Z1871,Z4754,Z6974⟩,⟨Z724,(R u112 Z2275 112),(R Z5749 u120 120),(R (R Z7212 u74 74) u122 122)⟩,⟨Z1122,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R Z6338 u122 122),(R Z7538 u125 125)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u96 Z1606 96),Z3525,Z6820⟩,⟨Z378,(R u118 Z1960 118),Z5010,(R Z7038 u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2346 u105 105) u125 125),(R Z5865 u120 120),(R (R Z7264 u74 74) u125 125)⟩,⟨Z1188,(R Z3078 u52 52),(R Z6444 u123 123),(R Z7604 u125 125)⟩⟩,⟨⟨Z190,(R u96 Z1656 96),Z3670,Z6892⟩,⟨(R u75 Z558 75),(R u48 Z2032 48),Z5192,(R Z7093 u123 123)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2408 48),(R Z6022 u123 123),(R Z7416 u105 105)⟩,⟨Z1327,(R u112 (R u96 Z3306 96) 112),(R Z6589 u122 122),(R Z7665 u123 123)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1812 u97 97) u115 115),Z3827,(R Z6944 u123 123)⟩,⟨(R (R Z640 u5 5) u9 9),Z2146,(R Z5583 u120 120),(R Z7150 u123 123)⟩,⟨(R u116 Z1028 116),(R u112 Z2477 112),Z6136,Z7489⟩,⟨(R u96 Z1452 96),Z3351,(R Z6731 u74 74),(R (R Z7816 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u96 Z1556 96),Z3447,Z6797⟩,⟨Z340,(R (R (R Z1897 u5 5) u33 33) u53 53),Z4854,Z7001⟩,⟨(R Z747 u11 11),(R u112 Z2286 112),(R Z5785 u120 120),(R (R Z7220 u74 74) u105 105)⟩,⟨(R u118 Z1131 118),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z6353,(R Z7545 u125 125)⟩⟩,⟨⟨Z159,(R u32 Z1636 32),Z3618,(R Z6828 u125 125)⟩,⟨Z405,(R u118 (R u98 Z1969 98) 118),Z5070,(R Z7044 u74 74)⟩,⟨Z883,(R u48 Z2364 48),(R Z5870 u120 120),(R (R (R Z7275 u74 74) u105 105) u122 122)⟩,⟨(R u32 Z1209 32),Z3115,Z6457,(R Z7611 u125 125)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1751 98),Z3701,(R Z6902 u74 74)⟩,⟨(R u75 (R Z562 u73 73) 75),(R u48 Z2048 48),Z5267,(R Z7100 u105 105)⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2432 112),Z6052,(R Z7431 u122 122)⟩,⟨(R u89 Z1388 89),Z3320,(R (R Z6642 u105 105) u122 122),(R (R Z7685 u122 122) u123 123)⟩⟩,⟨⟨Z289,(R (R Z1817 u97 97) u115 115),Z3852,Z6950⟩,⟨Z659,Z2203,Z5692,(R (R Z7172 u123 123) u125 125)⟩,⟨Z1036,(R u112 Z2481 112),(R Z6174 u74 74),(R Z7498 u122 122)⟩,⟨Z1466,Z3375,(R Z6745 u122 122),Z1466⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u89 Z1497 89),Z3394,(R Z6756 u74 74)⟩,⟨Z298,(R u98 Z1846 98),Z3868,(R Z6958 u125 125)⟩,⟨Z671,(R u48 Z2253 48),Z5741,(R (R Z7200 u74 74) u123 123)⟩,⟨Z1071,(R u50 (R u49 Z2531 49) 50),Z6298,(R Z7505 u105 105)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u32 Z1577 32),Z3500,Z6806⟩,⟨Z352,(R (R Z1920 u97 97) u117 117),Z4897,(R Z7013 u122 122)⟩,⟨(R u75 Z768 75),Z2312,(R Z5849 u120 120),(R (R Z7231 u74 74) u105 105)⟩,⟨Z1148,(R u50 Z2957 50),Z6402,(R (R Z7566 u123 123) u125 125)⟩⟩,⟨⟨Z173,(R u96 Z1648 96),Z3649,(R Z6860 u122 122)⟩,⟨(R Z482 u9 9),Z1990,Z5145,Z7068⟩,⟨Z920,(R u112 Z2385 112),Z5956,Z7403⟩,⟨(R u96 Z1232 96),Z3211,(R Z6465 u105 105),(R (R Z7632 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u98 (R Z1763 u97 97) 98) u114 114),Z3759,(R Z6909 u74 74)⟩,⟨(R Z590 u11 11),(R u112 Z2071 112),(R Z5309 u120 120),(R Z7111 u105 105)⟩,⟨Z992,(R u48 Z2457 48),(R Z6076 u105 105),(R Z7461 u105 105)⟩,⟨(R u32 Z1431 32),Z3326,Z6717,(R Z7775 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1516 u125 125),Z3417,(R (R Z6763 u74 74) u125 125)⟩,⟨Z309,(R u116 (R u98 Z1856 98) 116),Z3881,(R Z6968 u122 122)⟩,⟨(R Z720 u74 74),(R u112 Z2269 112),Z5745,(R Z7206 u74 74)⟩,⟨(R (R Z1094 u81 81) u117 117),(R (R u116 (R Z2680 u114 114) 116) u120 120),Z6318,(R Z7532 u105 105)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1601 96),Z3519,(R Z6815 u122 122)⟩,⟨Z359,Z1933,Z4932,(R (R Z7021 u105 105) u125 125)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2342 u105 105) u125 125),Z5856,(R Z7257 u74 74)⟩,⟨(R u119 Z1181 119),(R u50 Z2966 50),(R Z6422 u105 105),Z7597⟩⟩,⟨⟨Z185,(R u96 Z1653 96),Z3663,(R Z6884 u74 74)⟩,⟨(R u75 Z547 75),(R u119 Z2022 119),Z5185,Z7087⟩,⟨(R (R Z934 u81 81) u114 114),(R u48 Z2402 48),Z5994,Z7411⟩,⟨(R u121 (R u89 Z1293 89) 121),(R u48 (R u32 Z3283 32) 48),(R Z6485 u123 123),(R Z7659 u125 125)⟩⟩,⟨⟨Z262,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3764,Z6937⟩,⟨Z622,(R (R (R Z2109 u9 9) u33 33) u57 57),Z5417,(R Z7144 u125 125)⟩,⟨(R u116 Z1019 116),(R u112 Z2474 112),Z6120,(R (R Z7486 u122 122) u123 123)⟩,⟨(R u96 Z1446 96),Z3333,Z6723,(R (R Z7800 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1547 96),Z3443,(R Z6790 u122 122)⟩,⟨(R (R Z323 u3 3) u5 5),Z1873,Z4763,(R Z6975 u105 105)⟩,⟨Z738,(R u112 Z2279 112),Z5750,(R (R Z7213 u74 74) u123 123)⟩,⟨(R u118 Z1125 118),(R (R u118 (R Z2786 u114 114) 118) u120 120),(R Z6340 u122 122),(R Z7539 u105 105)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1607 96),Z3613,Z6821⟩,⟨Z379,(R u118 (R u98 Z1962 98) 118),Z5049,(R Z7039 u74 74)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z2347 u105 105) u125 125),Z5866,(R (R Z7269 u74 74) u122 122)⟩,⟨(R u119 Z1190 119),(R (R Z3101 u122 122) u123 123),(R Z6445 u125 125),(R Z7605 u105 105)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1657 96),Z3684,(R Z6894 u105 105)⟩,⟨(R u75 (R Z559 u73 73) 75),(R u48 Z2039 48),Z5263,(R Z7094 u125 125)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2410 48),Z6030,(R Z7420 u122 122)⟩,⟨(R u89 Z1335 89),(R u112 (R u96 Z3309 96) 112),(R Z6591 u122 122),(R Z7666 u125 125)⟩⟩,⟨⟨Z276,(R Z1813 u97 97),Z3829,(R Z6945 u125 125)⟩,⟨(R (R Z643 u5 5) u9 9),(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z5649 u120 120),(R (R Z7155 u105 105) u122 122)⟩,⟨(R u116 Z1030 116),(R u112 Z2478 112),(R Z6142 u105 105),Z7492⟩,⟨(R u96 Z1456 96),Z3352,Z6734,(R (R Z7817 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1558 96),Z3452,Z6798⟩,⟨Z342,Z1899,Z4857,(R Z7002 u105 105)⟩,⟨(R Z749 u11 11),(R u112 Z2287 112),Z5788,(R (R Z7224 u74 74) u122 122)⟩,⟨(R u118 Z1134 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6365,(R (R Z7550 u105 105) u123 123)⟩⟩,⟨⟨(R Z162 u3 3),(R u32 Z1642 32),Z3619,Z6848⟩,⟨Z471,(R u118 Z1970 118),Z5071,(R Z7045 u74 74)⟩,⟨Z894,(R u112 Z2375 112),(R Z5871 u120 120),(R (R (R Z7277 u74 74) u105 105) u125 125)⟩,⟨(R u32 Z1215 32),Z3121,Z6458,(R (R Z7615 u105 105) u122 122)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1753 98),Z3703,(R Z6903 u74 74)⟩,⟨(R u75 (R Z564 u73 73) 75),(R u48 Z2050 48),Z5298,(R Z7104 u122 122)⟩,⟨(R (R Z985 u81 81) u115 115),(R u112 Z2433 112),Z6053,Z7453⟩,⟨(R u75 Z1394 75),Z3321,(R (R Z6706 u122 122) u125 125),(R (R Z7686 u122 122) u125 125)⟩⟩,⟨⟨Z292,Z1818,Z3854,Z6951⟩,⟨(R Z665 u73 73),(R u75 Z2224 75),(R Z5704 u120 120),(R Z7190 u74 74)⟩,⟨Z1042,(R u112 Z2482 112),(R Z6185 u74 74),(R Z7499 u123 123)⟩,⟨Z1475,Z3378,(R Z6750 u74 74),Z1475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13188 ok13188)
