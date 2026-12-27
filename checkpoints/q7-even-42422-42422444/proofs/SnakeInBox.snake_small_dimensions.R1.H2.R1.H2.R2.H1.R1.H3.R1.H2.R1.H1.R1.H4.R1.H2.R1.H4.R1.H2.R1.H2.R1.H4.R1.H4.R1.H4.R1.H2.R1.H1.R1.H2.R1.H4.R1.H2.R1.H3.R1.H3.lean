import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s17135 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 909804098730672140) (lf 1171593) (lf 1171593)) (node (lf 64324987412501) (lf 7305793452179133595690) (lf 64324987412501) (lf 64324987412501)) (lf 6241755165) (lf 9298140884738121613342)) (node (node (lf 46731190542357) (lf 675621315750838292) (lf 46731190542357) (lf 46731190542357)) (lf 4228341807) (lf 1657395039200477232) (lf 88520752775190)) (node (node (lf 34636696870927) (lf 765694407810039830) (lf 34636696870927) (lf 34636696870927)) (lf 119310502109321) (lf 3506497) (lf 108862456627270)) (node (node (lf 12483674283) (lf 7305658340891777351716) (lf 12483674283) (lf 12483674283)) (lf 6040502355) (lf 6862972505321892069400) (lf 891787497708077064))) (node (node (node (lf 39585103085577) (lf 6051225688587089690638) (lf 39585103085577) (lf 39585103085577)) (node (lf 3825655849) (lf 909834881834975282) (lf 3825655849) (lf 3825655849)) (lf 8523604055) (lf 88521021857818)) (node (node (lf 47832447049751) (lf 747678910191550484) (lf 47832447049751) (lf 47832447049751)) (lf 499761) (lf 2039993) (lf 882795691481792545)) (node (node (lf 270353) (lf 909809593604456470) (lf 270353) (lf 270353)) (lf 42336231399437) (lf 3514795) (lf 630578722407284744)) (node (node (lf 12684992683) (lf 7305793448880598712356) (lf 12684992683) (lf 12684992683)) (lf 121510330671253) (lf 8043564128240474112028) (lf 74774978641928))) (node (node (node (lf 112711552868493) (lf 7305658328797149446158) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 891820486144081988) (lf 34638576115755) (lf 34638576115755)) (lf 1827037) (lf 725164211797442572)) (node (node (lf 119309428007061) (lf 7453376399873705295892) (lf 119309428007061) (lf 119309428007061)) (lf 9445588753034933305504) (lf 2089183) (lf 91270270582822)) (node (node (lf 3154452519) (lf 747682206042079258) (lf 3154452519) (lf 3154452519)) (lf 13758931085) (lf 3539325) (lf 7231799291609604079624)) (node (node (lf 97318524510375) (lf 7231889380094826070054) (lf 97318524510375) (lf 97318524510375)) (lf 14564384921) (lf 8043708243428550230044) (lf 7231862344203410636812))) (node (node (node (lf 96217938927759) (lf 78073110609934) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107771) (lf 111058862637130) (lf 8389107771) (lf 8389107771)) (lf 16711753897) (lf 88520216494094)) (node (node (lf 1286173) (lf 7305649325995941199894) (lf 1286173) (lf 1286173)) (lf 47284235075655) (lf 3408153) (lf 108862456250418)) (node (node (lf 97318121808009) (lf 7305793443383040573466) (lf 97318121808009) (lf 97318121808009)) (lf 13893197967) (lf 6863008529720864587792) (lf 7231862342004387381256)) (node (node (lf 11879702673) (lf 7453376409769309945894) (lf 11879702673) (lf 11879702673)) (lf 104575551798932480008470554) (lf 8043600158137004769310) (lf 765688907970199564)))) (node (node (node (node (lf 1237135) (lf 666610813532012558) (lf 1237135) (lf 1237135)) (node (lf 103915996881045) (lf 882798993640816682) (lf 103915996881045) (lf 103915996881045)) (lf 16980353243) (lf 837765195719196718)) (node (node (lf 46182978224149) (lf 7231862348601457147924) (lf 46182978224149) (lf 46182978224149)) (lf 4228243487) (lf 68177774944340) (lf 88520753365014)) (node (node (lf 86441664369572614550765582) (lf 909809593067388950) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 50033081294923) (lf 3490125) (lf 108860309192774)) (node (node (lf 33538124898341) (lf 747687706284572708) (lf 33538124898341) (lf 33538124898341)) (lf 48933972369429) (lf 6198817663272125448220) (lf 74774978379784))) (node (node (node (lf 13490135177) (lf 7453178238191565750286) (lf 13490135177) (lf 13490135177)) (node (lf 8120639513) (lf 909835981346619442) (lf 8120639513) (lf 8120639513)) (lf 14967070935) (lf 1157516372826439688)) (node (node (lf 47282624118807) (lf 7453250299084138692628) (lf 47282624118807) (lf 47282624118807)) (lf 1564849) (lf 69827243499579) (lf 1157533966891794468)) (node (node (lf 1319057) (lf 82471560314902) (lf 1319057) (lf 1319057)) (lf 114912724082885) (lf 3375473) (lf 7231763262812585050120)) (node (node (lf 11879686285) (lf 882795695105933348) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 8043591149838238384156) (lf 639588118403596300))) (node (node (node (lf 112161729937549) (lf 747675611656667150) (lf 112161729937549) (lf 112161729937549)) (node (lf 67624193450011) (lf 909834885056249924) (lf 67624193450011) (lf 67624193450011)) (lf 1826977) (lf 891801246301208588)) (node (node (lf 50029859676187) (lf 909808496374530068) (lf 50029859676187) (lf 50029859676187)) (lf 5100863557) (lf 1056889) (lf 93467145814058)) (node (node (lf 100067236446375) (lf 7231889373497756303386) (lf 100067236446375) (lf 100067236446375)) (lf 44535523139599) (lf 3539327) (lf 6051225685288554807304)) (node (node (lf 11745452199) (lf 765703203903062054) (lf 11745452199) (lf 11745452199)) (lf 16711885001) (lf 9150566931048665137180) (lf 738667312487628812))) (node (node (node (lf 9346855575561) (lf 882783600075374606) (lf 9346855575561) (lf 9346855575561)) (lf 8389107741) (lf 16644636840) (lf 1157516373631746068)) (node (node (lf 85837127663781805736280076) (lf 738672810448420886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535120453701) (lf 3391773) (lf 8657715250)) (node (node (lf 11342749833) (lf 882790197547794458) (lf 11342749833) (lf 11342749833)) (lf 5436465225) (lf 9297996761853464100880) (lf 738665113464373256)) (node (node (lf 32439284441139) (lf 909818389697478694) (lf 32439284441139) (lf 32439284441139)) (lf 122060556427466) (lf 8043618172535514284062) (lf 891789696731332620)))) (node (node (node (node (lf 1630359) (lf 666610818363850766) (lf 1630359) (lf 1630359)) (node (lf 1499191) (lf 891806192895574058) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 8043735278220454035508)) (node (node (lf 116558702772373) (lf 738671710534139924) (lf 116558702772373) (lf 116558702772373)) (lf 12819325103) (lf 2039991) (lf 88521021210650)) (node (node (lf 105014032031887) (lf 7305793441184017317910) (lf 105014032031887) (lf 105014032031887)) (lf 120410416455883) (lf 3359063) (lf 8187953185)) (node (node (lf 11068316686594672508940) (lf 765702102109732900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 46734814781461) (lf 7895918118056491204636) (lf 7453376393276635529224))) (node (node (node (lf 24740957921293) (lf 738668407570071566) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622745) (lf 111056177938482) (lf 12416622745) (lf 12416622745)) (lf 14967038111) (lf 909801896485855240)) (node (node (lf 13745439023113) (lf 891794094777843732) (lf 13745439023113) (lf 13745439023113)) (lf 1548465) (lf 69277487677498) (lf 91270270042150)) (node (node (lf 3489988645) (lf 738675006787321882) (lf 3489988645) (lf 3489988645)) (lf 13758980293) (lf 3506545) (lf 5534689829625983565832)) (node (node (lf 12684992653) (lf 891802894360690724) (lf 12684992653) (lf 12684992653)) (lf 999917878962077846) (lf 7822257242551085383708) (lf 666609718852222988))) (node (node (node (lf 43432789811215) (lf 7453250295785603809294) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924883483) (lf 909835981883523142) (lf 67623924883483) (lf 67623924883483)) (lf 1810593) (lf 88520082276364)) (node (node (lf 49481915793435) (lf 81372048687124) (lf 49481915793435) (lf 49481915793435)) (lf 116561924391109) (lf 2105593) (lf 1157533967294447658)) (node (node (lf 10920724719606218145800) (lf 765696606833295386) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 52232104501263) (lf 6641530507245635469328) (lf 7231817306008113594376)) (node (node (lf 12819226767) (lf 909818389160411174) (lf 12819226767) (lf 12819226767)) (lf 67626206978131) (lf 8043537107742221467678) (lf 7231871351402665394188))) (node (node (node (lf 97316511015053) (lf 891790799732785166) (lf 97316511015053) (lf 97316511015053)) (lf 16980091067) (lf 2064556) (lf 882794047583322132)) (node (node (lf 121506572230805) (lf 7453232285785140805654) (lf 121506572230805) (lf 121506572230805)) (lf 48933166948361) (lf 3490079) (lf 909834887673495620)) (node (node (lf 32438747504683) (lf 891797396802551834) (lf 32438747504683) (lf 32438747504683)) (lf 14027448521) (lf 6641530511643681980440) (lf 747672313121783816)) (node (node (lf 1482805) (lf 91267653058598) (lf 1482805) (lf 1482805)) (lf 6241869909) (lf 9371783745845017919518) (lf 76974001635340)))) (node (node (node (node (lf 22541666230281) (lf 675618012786769934) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 93466273660970) (lf 30239992635415) (lf 30239992635415)) (lf 6376087631) (lf 981886980865081402)) (node (node (lf 1237015) (lf 7231871355800711905300) (lf 1237015) (lf 1237015)) (lf 12819292319) (lf 2089175) (lf 88521021472794)) (node (node (lf 1318945) (lf 7453376400973216923670) (lf 1318945) (lf 1318945)) (lf 14631420107) (lf 3408225) (lf 8658042996)) (node (node (lf 103915460059301) (lf 909817289648783396) (lf 103915460059301) (lf 103915460059301)) (lf 64327135043605) (lf 9297870667660967264284) (lf 909801897023062024))) (node (node (node (lf 24191134990349) (lf 738668409717555214) (lf 24191134990349) (lf 24191134990349)) (node (lf 33539064487963) (lf 8187953202) (lf 33539064487963) (lf 33539064487963)) (lf 778333) (lf 88519813791752)) (node (node (lf 101715094462613) (lf 81372048146452) (lf 101715094462613) (lf 101715094462613)) (lf 1515681) (lf 140754468700348) (lf 1157532867514368038)) (node (node (lf 12080971941) (lf 747682203894595610) (lf 12080971941) (lf 12080971941)) (lf 13758980237) (lf 3391869) (lf 666607519426314248)) (node (node (lf 26941189316623) (lf 90167738777636) (lf 26941189316623) (lf 26941189316623)) (lf 5973385241) (lf 9297996768450533867548) (lf 7231817308207136849932))) (node (node (node (lf 42884040736783) (lf 882783596854001678) (lf 42884040736783) (lf 42884040736783)) (node (lf 104466222637210) (lf 108859839103046) (lf 104466222637210) (lf 104466222637210)) (lf 2105553) (lf 765700456868823054)) (node (node (lf 119857371906203) (lf 7453178242589612261398) (lf 119857371906203) (lf 119857371906203)) (lf 1630279) (lf 3457297) (lf 93469293838378)) (node (node (lf 11342766245) (lf 909811792090644506) (lf 11342766245) (lf 11342766245)) (lf 14027448519) (lf 7895918111459421437968) (lf 693629117190586376)) (node (node (lf 3288670225) (lf 7305793449980110340134) (lf 3288670225) (lf 3288670225)) (lf 67626072694859) (lf 8043564129339985739806) (lf 747674512145039372))) (node (node (node (lf 7674638256168252850316) (lf 78073513525262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992669) (lf 2080942) (lf 88520619147284)) (node (node (lf 1302559) (lf 765694403380854806) (lf 1302559) (lf 1302559)) (lf 14564270279) (lf 3457327) (lf 909835981346619425)) (node (node (lf 102816082665643) (lf 84670180638746) (lf 102816082665643) (lf 102816082665643)) (lf 14027399313) (lf 6641539518842936737816) (lf 765686708946944008)) (node (node (lf 33538661834773) (lf 909820588183666730) (lf 33538661834773) (lf 33538661834773)) (lf 6241820749) (lf 8043708244528061857822) (lf 891789699818504204))))) (node (node (node (node (node (lf 1237129) (lf 76973599244300) (lf 1237129) (lf 1237129)) (node (lf 33538661720085) (lf 7453367404769078444074) (lf 33538661720085) (lf 33538661720085)) (lf 8389369885) (lf 9371927861033094037534)) (node (node (lf 46732801155093) (lf 675621316153491476) (lf 46732801155093) (lf 46732801155093)) (lf 4228341791) (lf 1657395039200477232) (lf 909809593067249686)) (node (node (lf 52228882915343) (lf 765694408212693014) (lf 52228882915343) (lf 52228882915343)) (lf 13490495625) (lf 3522881) (lf 108860309143622)) (node (node (lf 1417261) (lf 7453232293481722200100) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 8043591147639215128600) (lf 909801896485994504))) (node (node (node (lf 39585103151113) (lf 6272586617472006963214) (lf 39585103151113) (lf 39585103151113)) (node (lf 3825655833) (lf 107757643006002) (lf 3825655833) (lf 3825655833)) (lf 6376054815) (lf 725164211529007112)) (node (node (lf 29688827412503) (lf 765693303869227028) (lf 29688827412503) (lf 29688827412503)) (lf 96718788214909369626001440) (lf 69827377979483) (lf 882795695575695396)) (node (node (lf 1319071) (lf 909809596288811030) (lf 1319071) (lf 1319071)) (lf 44535388872717) (lf 3539297) (lf 6051171642093026263048)) (node (node (lf 11611234445) (lf 7453367401470543560740) (lf 11611234445) (lf 11611234445)) (lf 120960776315076) (lf 6862999529118679597084) (lf 74774978920456))) (node (node (node (lf 112711552966797) (lf 7453232281387094294542) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115739) (lf 891820486546735172) (lf 34638576115739) (lf 34638576115739)) (lf 1827033) (lf 1157516373094875148)) (node (node (lf 7969822190145161576584) (lf 891794097865015316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1613893) (lf 2089151) (lf 91268123099174)) (node (node (lf 3691323431) (lf 747682208323780634) (lf 3691323431) (lf 3691323431)) (lf 14832738445) (lf 3359103) (lf 675614716399370248)) (node (node (lf 11879702699) (lf 7305676356389798494246) (lf 11879702699) (lf 11879702699)) (lf 14564368585) (lf 8043735265026314502172) (lf 7305649320498383061004))) (node (node (node (lf 11745353871) (lf 78073513263118) (lf 11745353871) (lf 11745353871)) (node (lf 4094074925) (lf 8188231762) (lf 4094074925) (lf 4094074925)) (lf 2031816) (lf 725162013311025172)) (node (node (lf 15944730714125) (lf 7453223278585886048278) (lf 15944730714125) (lf 15944730714125)) (lf 118211393167559) (lf 3424537) (lf 108860308766770)) (node (node (lf 11879653541) (lf 7453367395972985421850) (lf 11879653541) (lf 11879653541)) (lf 14966972615) (lf 7822239221555506102288) (lf 7305649318299359805448)) (node (node (lf 11879686313) (lf 891803991187963942) (lf 11879686313) (lf 11879686313)) (lf 104576584825608357357895706) (lf 7379535385880762466334) (lf 765688910251900940)))) (node (node (node (node (lf 1368207) (lf 7453151216593801478158) (lf 1368207) (lf 1368207)) (node (lf 103366442524836) (lf 7453376411968333201450) (lf 103366442524836) (lf 103366442524836)) (lf 14832853149) (lf 9150422825756193669166)) (node (node (lf 46182978256917) (lf 7305649324896429572116) (lf 46182978256917) (lf 46182978256917)) (lf 8523341871) (lf 68177573347380) (lf 738678859909857306)) (node (node (lf 87421577519247) (lf 82468875419670) (lf 87421577519247) (lf 87421577519247)) (lf 5235114059) (lf 3457359) (lf 7785300001)) (node (node (lf 24741897609229) (lf 7231889378995314442276) (lf 24741897609229) (lf 24741897609229)) (lf 51132995625029) (lf 6346391615862070296604) (lf 7453367386077380771848))) (node (node (node (lf 110512261177481) (lf 693632415725469710) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639157) (lf 108857154650162) (lf 12416639157) (lf 12416639157)) (lf 14967070927) (lf 882780298318979080)) (node (node (lf 10671562903) (lf 765693306016710676) (lf 10671562903) (lf 10671562903)) (lf 1564833) (lf 69277555056730) (lf 765703198936973345)) (node (node (lf 1351717) (lf 7231862351899992031258) (lf 1351717) (lf 1351717)) (lf 14027432139) (lf 3408241) (lf 7453124191697502322696)) (node (node (lf 103915460010125) (lf 7453376408669798318116) (lf 103915460010125) (lf 103915460010125)) (lf 52232641470487) (lf 6863008536317934354460) (lf 639588120685297676))) (node (node (node (lf 112161730035853) (lf 765690005334343694) (lf 112161730035853) (lf 112161730035853)) (node (lf 32439015923739) (lf 107759924822084) (lf 32439015923739) (lf 32439015923739)) (lf 1810649) (lf 1157533965281181708)) (node (node (lf 50031738724379) (lf 909808496777183252) (lf 50031738724379) (lf 50031738724379)) (lf 5637734469) (lf 1056881) (lf 882798996258062378)) (node (node (lf 1384489) (lf 7305676349792728727578) (lf 1384489) (lf 1384489)) (lf 44535523106831) (lf 5829855753602429288464) (lf 6125012661583527231496)) (node (node (lf 12819226795) (lf 765703204305715238) (lf 12819226795) (lf 12819226795)) (lf 14564270233) (lf 9298140883638609985564) (lf 738667312890281996))) (node (node (node (lf 82209907429036952849072140) (lf 882783600478027790) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685107381) (lf 16644636840) (lf 765700457271476244)) (node (node (lf 85837127663781805736230924) (lf 6272640665065582018582) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 40136939708425) (lf 3490077) (lf 10805526578)) (node (node (lf 12416524425) (lf 7453376403172240179226) (lf 12416524425) (lf 12416524425)) (lf 5436416017) (lf 9371783738148436525072) (lf 738665113867026440)) (node (node (lf 3624304691) (lf 909818391979180070) (lf 3624304691) (lf 3624304691)) (lf 999920078253801626) (lf 837756399626174494) (lf 909804095509250060)))) (node (node (node (node (lf 1630375) (lf 5682272792713718054926) (lf 1630375) (lf 1630375)) (node (lf 31339772796967) (lf 909820588720734250) (lf 31339772796967) (lf 31339772796967)) (lf 16980353229) (lf 8043618185729653817398)) (node (node (lf 116560313385109) (lf 738671710936793108) (lf 116560313385109) (lf 116560313385109)) (lf 12819325087) (lf 17114800343) (lf 882794047985975322)) (node (node (lf 122606218076303) (lf 882787995840184342) (lf 122606218076303) (lf 122606218076303)) (lf 119860593524939) (lf 3391835) (lf 10805526610)) (node (node (lf 97318390292645) (lf 765702104794087460) (lf 97318390292645) (lf 97318390292645)) (lf 64327135158293) (lf 8043492070646436053020) (lf 891787498513547272))) (node (node (node (lf 42333143965709) (lf 7231862345302922264590) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 111058459639858) (lf 16711622837) (lf 16711622837)) (lf 17114587343) (lf 909801900177178632)) (node (node (lf 84626873552489231146975240) (lf 909808493555761172) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1548449) (lf 68727732084797) (lf 91268122558502)) (node (node (lf 3490021413) (lf 738675009069023258) (lf 3490021413) (lf 3490021413)) (lf 112713566560397) (lf 3539313) (lf 6051198663690790535176)) (node (node (lf 6936768500368374268044) (lf 909817290185850916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5973401685) (lf 8043618171436002656284) (lf 675616917704327180))) (node (node (node (lf 25290780835855) (lf 765690007481827342) (lf 25290780835855) (lf 25290780835855)) (node (lf 103916399583387) (lf 909835984165224518) (lf 103916399583387) (lf 103916399583387)) (lf 1777873) (lf 725164211931660302)) (node (node (lf 49481915809819) (lf 693636809342795798) (lf 49481915809819) (lf 49481915809819)) (lf 13691846853) (lf 3482023) (lf 909820591874850858)) (node (node (lf 10920724719606218129416) (lf 765696607235948570) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 100948774286038799349235726) (lf 6862891436130552741904) (lf 7305604282303086018568)) (node (node (lf 7010555477762724118670) (lf 91264968441894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 67626341195859) (lf 6862963501421172195358) (lf 7305658327697637818380))) (node (node (node (lf 114908697059469) (lf 909805195557945358) (lf 114908697059469) (lf 114908697059469)) (lf 12685058221) (lf 1671340) (lf 891801246838079508)) (node (node (lf 121506572230797) (lf 747680007018823702) (lf 121506572230797) (lf 121506572230797)) (lf 12101460473106039078920) (lf 3424553) (lf 107762944720964)) (node (node (lf 3087368235) (lf 909811792627712026) (lf 3087368235) (lf 3087368235)) (lf 14027448465) (lf 6862891440528599253016) (lf 7231889363602151653384)) (node (node (lf 31339638579237) (lf 91267653337126) (lf 31339638579237) (lf 31339638579237)) (lf 6241869901) (lf 8043681222930297585694) (lf 882782500563746828)))) (node (node (node (node (lf 40133852274697) (lf 7305586271203111387150) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639143) (lf 93466676314154) (lf 12416639143) (lf 12416639143)) (lf 8523604059) (lf 9150566947541339553850)) (node (node (lf 30238650343447) (lf 7305658332095684329492) (lf 30238650343447) (lf 30238650343447)) (lf 12819226783) (lf 2089143) (lf 141297579606042)) (node (node (lf 270367) (lf 891795195094941718) (lf 270367) (lf 270367)) (lf 1679437) (lf 3440993) (lf 6272523563778688778248)) (node (node (lf 95119232770189) (lf 90165456814116) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632852) (lf 9371657643955939688476) (lf 909801899304763400))) (node (node (node (lf 41783321034765) (lf 738668411999256590) (lf 41783321034765) (lf 41783321034765)) (node (lf 67624059232307) (lf 8188231730) (lf 67624059232307) (lf 67624059232307)) (lf 778329) (lf 74775448682504)) (node (node (lf 119307280507029) (lf 7453367392674450538516) (lf 119307280507029) (lf 119307280507029)) (lf 2105529) (lf 2089087) (lf 1157533967026012198)) (node (node (lf 12081004709) (lf 7231871359099246788634) (lf 12081004709) (lf 12081004709)) (lf 14027432133) (lf 3416479) (lf 666607519828967432)) (node (node (lf 25841409253391) (lf 90168141430820) (lf 25841409253391) (lf 25841409253391)) (lf 5973286937) (lf 9371783744745506291740) (lf 7305604284502109274124))) (node (node (node (lf 10671497359) (lf 891790796242960398) (lf 10671497359) (lf 10671497359)) (node (lf 4094124085) (lf 108859839381574) (lf 4094124085) (lf 4094124085)) (lf 9445732885817342951584) (lf 88520215904270)) (node (node (lf 981886983952629915) (lf 693636813771980822) (lf 981886983952629915) (lf 981886983952629915)) (lf 47834058006599) (lf 3490065) (lf 93469293887530)) (node (node (lf 11879653543) (lf 84667898675226) (lf 11879653543) (lf 11879653543)) (lf 122609439695047) (lf 8043492064049366286352) (lf 693629117593239560)) (node (node (lf 7583703057) (lf 882796791933206566) (lf 7583703057) (lf 7583703057)) (lf 50033349713947) (lf 7822230222052832739358) (lf 765688905822715916))) (node (node (node (lf 7674638256168252850312) (lf 78073513803790) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16980091053) (lf 1687726) (lf 725164212468531222)) (node (node (lf 17044242358287) (lf 7305676347593705472022) (lf 17044242358287) (lf 17044242358287)) (lf 14027399365) (lf 3375425) (lf 909835985037639750)) (node (node (lf 102266259734699) (lf 84670583291930) (lf 102266259734699) (lf 102266259734699)) (lf 50033618231379) (lf 6862900447727854010392) (lf 765686711228645384)) (node (node (lf 64325524299827) (lf 93463991697450) (lf 64325524299827) (lf 64325524299827)) (lf 8389369941) (lf 8043744273325080887326) (lf 891789700221157388))))) (node (node (node (node (node (lf 1368201) (lf 76974001897484) (lf 1368201) (lf 1368201)) (node (lf 64324987297813) (lf 882798990956462122) (lf 64324987297813) (lf 64324987297813)) (lf 14832853205) (lf 8043618178033072422952)) (node (node (lf 28589181566997) (lf 693635709831168020) (lf 28589181566997) (lf 28589181566997)) (lf 8523341883) (lf 1657395039200477232) (lf 88520753037334)) (node (node (lf 52231030431771) (lf 882787994900512790) (lf 52231030431771) (lf 52231030431771)) (lf 7969930299079227113608) (lf 3547567) (lf 141300532674630)) (node (node (lf 26941055131685) (lf 747687703600218148) (lf 26941055131685) (lf 26941055131685)) (lf 48933972369477) (lf 8043618169236979400728) (lf 74772294025224))) (node (node (node (lf 10268844169) (lf 693632411296284686) (lf 10268844169) (lf 10268844169)) (node (lf 3825639465) (lf 107759924707378) (lf 3825639465) (lf 3825639465)) (lf 8523604047) (lf 738678858701897736)) (node (node (lf 47281013456919) (lf 7231889370199221420052) (lf 47281013456919) (lf 47281013456919)) (lf 1564861) (lf 69827377979451) (lf 891802890870751265)) (node (node (lf 1319069) (lf 82471157383190) (lf 1319069) (lf 1319069)) (lf 51132458639373) (lf 3359079) (lf 6272532570977943535624)) (node (node (lf 97318390243469) (lf 882795692421578788) (lf 97318390243469) (lf 97318390243469)) (lf 120960776315028) (lf 7379508363183486566428) (lf 7231763265011608305676))) (node (node (node (lf 94568470151309) (lf 747675608972312590) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624193450035) (lf 909834882371895364) (lf 67624193450035) (lf 67624193450035)) (lf 1827025) (lf 765700456734605324)) (node (node (lf 1269787) (lf 891794098267668500) (lf 1269787) (lf 1269787)) (lf 46734412161093) (lf 1056895) (lf 93461844148257)) (node (node (lf 3691372583) (lf 747682208726433818) (lf 3691372583) (lf 3691372583)) (lf 8117504253868195217548) (lf 3383707) (lf 675614718681071624)) (node (node (lf 11879702695) (lf 7453250308979743342630) (lf 11879702695) (lf 11879702695)) (lf 16711885013) (lf 8043744272225569259548) (lf 7453223273088327909388))) (node (node (node (lf 13892837519) (lf 7305793436785970806798) (lf 13892837519) (lf 13892837519)) (lf 4094074909) (lf 2031784) (lf 725164212334313492)) (node (node (lf 33537051025421) (lf 738672807764066326) (lf 33537051025421) (lf 33537051025421)) (lf 117661570236615) (lf 3490073) (lf 141300532297778)) (node (node (lf 101716168319113) (lf 882790194863439898) (lf 101716168319113) (lf 101716168319113)) (lf 14966972559) (lf 7896044212248988041232) (lf 7453223270889304653832)) (node (node (lf 11879686289) (lf 891803993469665318) (lf 11879686289) (lf 11879686289)) (lf 121510733373595) (lf 7527109338470707314718) (lf 765688910654554124)))) (node (node (node (node (lf 1630351) (lf 666610815679496206) (lf 1630351) (lf 1630351)) (node (lf 103366442524820) (lf 891806190211219498) (lf 103366442524820) (lf 103366442524820)) (lf 14832804045) (lf 7822257255745224917044)) (node (node (lf 117110136316053) (lf 7453223277486374420500) (lf 117110136316053) (lf 117110136316053)) (lf 8523341855) (lf 2089209) (lf 747686059164614682)) (node (node (lf 105014032031895) (lf 82471157121046) (lf 105014032031895) (lf 105014032031895)) (lf 6040420427) (lf 3391829) (lf 10805477458)) (node (node (lf 26941055082509) (lf 7305676355290286866468) (lf 26941055082509) (lf 26941055082509)) (lf 51132995624981) (lf 6862900449926877265948) (lf 882780301540491272))) (node (node (node (lf 900812294652559497) (lf 693632416128122894) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639129) (lf 108859436351538) (lf 12416639129) (lf 12416639129)) (lf 17114587355) (lf 882780302412906504)) (node (node (lf 963870386419859607) (lf 765693308298412052) (lf 963870386419859607) (lf 963870386419859607)) (lf 2105535) (lf 69277555056698) (lf 765703206922960934)) (node (node (lf 29140078370853) (lf 7305649328194964455450) (lf 29140078370853) (lf 29140078370853)) (lf 114912724082829) (lf 3457393) (lf 639585921662042120)) (node (node (lf 12684992677) (lf 891802891676336164) (lf 12684992677) (lf 12684992677)) (lf 47834326425623) (lf 8043600157037493141532) (lf 639588121087950860))) (node (node (node (lf 918828892453732493) (lf 7231889366900686536718) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67623924949035) (lf 107760327475268) (lf 67623924949035) (lf 67623924949035)) (lf 1810641) (lf 88520081948684)) (node (node (lf 50031738740763) (lf 81371645755412) (lf 50031738740763) (lf 50031738740763)) (lf 5637767237) (lf 2105599) (lf 891806189405683745)) (node (node (lf 22542605918217) (lf 7453250302382673575962) (lf 22542605918217) (lf 22542605918217)) (lf 43435743043599) (lf 7895891089861657165840) (lf 6272586614173472079880)) (node (node (lf 11745452175) (lf 882796790993535014) (lf 11745452175) (lf 11745452175)) (lf 9150562459341049888920) (lf 9371927859933582409756) (lf 6272640659568023879692))) (node (node (node (lf 82209907429036952849072136) (lf 891790797048430606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685107373) (lf 16980222125) (lf 1157518572655034388)) (node (node (lf 86322065875085) (lf 7231871356900223533078) (lf 86322065875085) (lf 86322065875085)) (lf 44535120453641) (lf 3522845) (lf 891820489163980868)) (node (node (lf 6789194545579406164104) (lf 891797394118197274) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7583965201) (lf 9372080975723843518480) (lf 747672310437429256)) (node (node (lf 3892740147) (lf 909818392381833254) (lf 3892740147) (lf 3892740147)) (lf 122060556427418) (lf 9150422816960100646942) (lf 76971317280780)))) (node (node (node (node (lf 891803995751956616) (lf 6051207674188580175886) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 31339772796951) (lf 909820591002435626) (lf 31339772796951) (lf 31339772796951)) (lf 14832738461) (lf 8043681238323460374586)) (node (node (lf 116560313417877) (lf 6272640663966070390804) (lf 116560313417877) (lf 116560313417877)) (lf 17114325179) (lf 17114800311) (lf 891801247240732698)) (node (node (lf 8191210140627843104918) (lf 882787998121885718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13826097355) (lf 3539291) (lf 8658042962)) (node (node (lf 97318390292621) (lf 882795691481907236) (lf 97318390292621) (lf 97318390292621)) (lf 64327403610181) (lf 711654510547943452) (lf 891787500795248648))) (node (node (node (lf 42334217707533) (lf 7305649321597894688782) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416524441) (lf 111058862293042) (lf 12416524441) (lf 12416524441)) (lf 14966972575) (lf 88519813513224)) (node (node (lf 84628054252200188107210772) (lf 81369363791892) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 2105533) (lf 14020102025499227422780) (lf 141298384650278)) (node (node (lf 99517413531813) (lf 738675009471676442) (lf 99517413531813) (lf 99517413531813)) (lf 14832738507) (lf 3449251) (lf 666607514997129224)) (node (node (lf 1433647) (lf 909817292467552292) (lf 1433647) (lf 1433647)) (lf 5973401673) (lf 837755300114546716) (lf 675616918106980364))) (node (node (node (lf 42882966880271) (lf 765690009763528718) (lf 42882966880271) (lf 42882966880271)) (node (lf 105015911211163) (lf 909835984567877702) (lf 105015911211163) (lf 105015911211163)) (lf 2105561) (lf 747686058359308302)) (node (node (lf 120409073901723) (lf 7231817313704694988822) (lf 120409073901723) (lf 120409073901723)) (lf 14228717765) (lf 3514795) (lf 93463991631905)) (node (node (lf 97318121824421) (lf 882790193923768346) (lf 97318121824421) (lf 97318121824421)) (lf 114912858300615) (lf 8043483056850111528976) (lf 7453178234893030866952)) (node (node (lf 3288719405) (lf 91267250143270) (lf 3288719405) (lf 3288719405)) (lf 52232909905947) (lf 8043555122140730982430) (lf 747674509460684812))) (node (node (node (lf 6493974569610265067656) (lf 909805197839646734) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058205) (lf 17114456239) (lf 88520618819604)) (node (node (lf 103914386137229) (lf 747680009300525078) (lf 103914386137229) (lf 103914386137229)) (lf 119310502125765) (lf 3522857) (lf 107762944999492)) (node (node (lf 3892674603) (lf 909811794909413402) (lf 3892674603) (lf 3892674603)) (lf 14027432137) (lf 7895909108658213191704) (lf 7305676339897124077576)) (node (node (lf 64325255864371) (lf 882798990016790570) (lf 64325255864371) (lf 64325255864371)) (lf 8389369947) (lf 7896125284738862252062) (lf 882782500966400012)))) (node (node (node (node (lf 21991843299337) (lf 675618014934253582) (lf 21991843299337) (lf 21991843299337)) (node (lf 12819292327) (lf 93466676592682) (lf 12819292327) (lf 12819292327)) (lf 6376087583) (lf 9298140900131284402234)) (node (node (lf 47830836387863) (lf 747678907507195924) (lf 47830836387863) (lf 47830836387863)) (lf 17114325167) (lf 139654621479094) (lf 88521021751322)) (node (node (lf 270365) (lf 891795197376643094) (lf 270365) (lf 270365)) (lf 44535388921925) (lf 3473761) (lf 630578717978099720)) (node (node (lf 11611234469) (lf 90167738515492) (lf 11611234469) (lf 11611234469)) (lf 102762974726248130400518164) (lf 6862945485923151052828) (lf 909801899707416584))) (node (node (node (lf 41784394776589) (lf 738668412401909774) (lf 41784394776589) (lf 41784394776589)) (node (lf 67624059232299) (lf 7453376426261984362564) (lf 67624059232299) (lf 67624059232299)) (lf 778321) (lf 725157614727577612)) (node (node (lf 101715094446217) (lf 882786898610257940) (lf 101715094446217) (lf 101715094446217)) (lf 1450145) (lf 14093889002893577273406) (lf 91270270304294)) (node (node (lf 1368103) (lf 7305658335394219212826) (lf 1368103) (lf 1368103)) (lf 114912724033677) (lf 3473789) (lf 6272568599774962565128)) (node (node (lf 34637770743823) (lf 90168141709348) (lf 34637770743823) (lf 34637770743823)) (lf 8120901657) (lf 8043681221830785957916) (lf 693631313932140556))) (node (node (node (lf 11745239183) (lf 909805195020877838) (lf 11745239183) (lf 11745239183)) (node (lf 4094124077) (lf 111058459705418) (lf 4094124077) (lf 4094124077)) (lf 581671) (lf 882794047180668942)) (node (node (lf 119859250954395) (lf 693636814174634006) (lf 119859250954395) (lf 119859250954395)) (lf 5839069255) (lf 3522833) (lf 107762944606258)) (node (node (lf 12416524455) (lf 84670180376602) (lf 12416524455) (lf 12416524455)) (lf 13893198023) (lf 8043591143241168617488) (lf 6272631650169745866760)) (node (node (lf 11879702701) (lf 882796794214907942) (lf 11879702701) (lf 11879702701)) (lf 67626072694811) (lf 8043591150937750011934) (lf 7231889365801174908940))) (node (node (node (lf 7674638256168252833928) (lf 7231799298206673846292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980091037) (lf 17047339182) (lf 738672810918182934)) (node (node (lf 34636696870935) (lf 7453250300183650320406) (lf 34636696870935) (lf 34636696870935)) (lf 114912455598217) (lf 3440961) (lf 108862456348742)) (node (node (lf 11678351531) (lf 84670583570458) (lf 11678351531) (lf 11678351531)) (lf 5772050515) (lf 7526983234382605828120) (lf 765686711631298568)) (node (node (lf 29140480991253) (lf 93466273398826) (lf 29140480991253) (lf 29140480991253)) (lf 6241820701) (lf 981871587702292510) (lf 909804096046317580))))) (node (node (node (node (node (lf 1630345) (lf 76974002176012) (lf 1630345) (lf 1630345)) (node (lf 101716973625493) (lf 882798993238163498) (lf 101716973625493) (lf 101716973625493)) (lf 14832853197) (lf 8043618180232095678508)) (node (node (lf 46181367611413) (lf 6125057704176870785044) (lf 46181367611413) (lf 46181367611413)) (lf 4228309023) (lf 68727329169461) (lf 88520753315862)) (node (node (lf 86441664369572614550798358) (lf 891795194289471510) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1663051) (lf 3490121) (lf 108859839004705)) (node (node (lf 26941055131661) (lf 747687705881919524) (lf 26941055131661) (lf 26941055131661)) (lf 64327403610195) (lf 7896125281440327368728) (lf 74774575726600))) (node (node (node (lf 13490069641) (lf 7231817309306648477710) (lf 13490069641) (lf 13490069641)) (node (lf 3825541145) (lf 107760327360562) (lf 3825541145) (lf 3825541145)) (lf 8523603999) (lf 747686057956655112)) (node (node (lf 47282624069655) (lf 7305676346494193844244) (lf 47282624069655) (lf 47282624069655)) (lf 1564857) (lf 68727731871803) (lf 891802894830452772)) (node (node (lf 1319065) (lf 82471560036374) (lf 1319065) (lf 1319065)) (lf 12249052440094493458444) (lf 3424615) (lf 639585917232857096)) (node (node (lf 11879686309) (lf 882795694703280164) (lf 11879686309) (lf 11879686309)) (lf 990910679573102740) (lf 7822230220953321111580) (lf 7453124193896525578252))) (node (node (node (lf 112160656195725) (lf 747675611254013966) (lf 112160656195725) (lf 112160656195725)) (node (lf 34638576050203) (lf 909834884653596740) (lf 34638576050203) (lf 34638576050203)) (lf 2105567) (lf 882794047046451212)) (node (node (lf 32437673631771) (lf 909808494092828692) (lf 32437673631771) (lf 32437673631771)) (lf 46184589230149) (lf 1056893) (lf 93469293297706)) (node (node (lf 29689901285415) (lf 765696602404110362) (lf 29689901285415) (lf 29689901285415)) (lf 1695823) (lf 3473791) (lf 675614719083724808)) (node (node (lf 11879702671) (lf 765703201621360678) (lf 11879702671) (lf 11879702671)) (lf 14564368537) (lf 981870488190664732) (lf 738667310205927436))) (node (node (node (lf 927837191354318991) (lf 7453367389375915655182) (lf 927837191354318991) (lf 927837191354318991)) (lf 4094009373) (lf 1638568) (lf 747686058761961492)) (node (node (lf 85837127663781805736280084) (lf 738672810045767702) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1646665) (lf 3522841) (lf 10805198898)) (node (node (lf 12416524453) (lf 882790197145141274) (lf 12416524453) (lf 12416524453)) (lf 8191291231262545068174) (lf 8043618164838932889616) (lf 738665111182671880)) (node (node (lf 11879653521) (lf 891803993872318502) (lf 11879653521) (lf 11879653521)) (lf 122610245001371) (lf 7896044219945569435678) (lf 882782497342373900)))) (node (node (node (node (lf 1368215) (lf 666610817961197582) (lf 1368215) (lf 1368215)) (node (lf 846777897163456660) (lf 891806192492920874) (lf 846777897163456660) (lf 846777897163456660)) (lf 16980353237) (lf 8043618184630142189620)) (node (node (lf 98966516727957) (lf 738671708252438548) (lf 98966516727957) (lf 98966516727957)) (lf 12819325111) (lf 2040023) (lf 765700457674129434)) (node (node (lf 122606218076311) (lf 82471559774230) (lf 122606218076311) (lf 122606218076311)) (lf 6040436811) (lf 3424597) (lf 8657993810)) (node (node (lf 33538124849165) (lf 7453250307880231714852) (lf 33538124849165) (lf 33538124849165)) (lf 64327135158341) (lf 7379409283991684235292) (lf 882780301943144456))) (node (node (node (lf 1155085) (lf 6125057700878335901710) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 108859839004722) (lf 12416622761) (lf 12416622761)) (lf 14967070879) (lf 1157533965012746248)) (node (node (lf 1253401) (lf 882786895388885012) (lf 1253401) (lf 1253401)) (lf 1548473) (lf 68177976049722) (lf 1157518573862993958)) (node (node (lf 2953117733) (lf 7453223280784909303834) (lf 2953117733) (lf 2953117733)) (lf 121509793849541) (lf 3482023) (lf 639585922064695304)) (node (node (lf 11611185293) (lf 891802893958037540) (lf 11611185293) (lf 11611185293)) (lf 12617996333166656798742) (lf 7379535384781250838556) (lf 6272559594774731063308))) (node (node (node (lf 25840603766799) (lf 7305676343195658960910) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949019) (lf 107760327753796) (lf 67623924949019) (lf 67623924949019)) (lf 2105565) (lf 88520082227212)) (node (node (lf 49480036745243) (lf 81372048408596) (lf 49480036745243) (lf 49480036745243)) (lf 117111747322053) (lf 2105597) (lf 891806193365336106)) (node (node (lf 31338833158153) (lf 765696604551594010) (lf 31338833158153) (lf 31338833158153)) (lf 52232104534031) (lf 5829873768000938803216) (lf 693629112761401352)) (node (node (lf 12819226791) (lf 891803990382493734) (lf 12819226791) (lf 12819226791)) (lf 1794139) (lf 6862945487022662680606) (lf 747674507313201164))) (node (node (node (lf 82209907429036952849055752) (lf 891790799330131982) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685107357) (lf 2064588) (lf 88520618557460)) (node (node (lf 103914386186389) (lf 7305658333195195957270) (lf 103914386186389) (lf 103914386186389)) (lf 44535120437257) (lf 3359007) (lf 1157533969039278148)) (node (node (lf 1400875) (lf 891797396399898650) (lf 1400875) (lf 1400875)) (lf 14027448525) (lf 5829873772398985314328) (lf 747672312719130632)) (node (node (lf 3892756531) (lf 91267250405414) (lf 3892756531) (lf 3892756531)) (lf 999920078253801626) (lf 9297996769550045495326) (lf 76973598982156)))) (node (node (node (node (lf 1122313) (lf 6272568603073497448462) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 909820591405088810) (lf 34638307680295) (lf 34638307680295)) (lf 6376087639) (lf 8043699252721969889338)) (node (node (lf 954862087519273109) (lf 747678905359712276) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819292335) (lf 16711868599) (lf 909815645750247450)) (node (node (lf 8191210140627843072142) (lf 882787998524538902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14631403723) (lf 3375457) (lf 8188231713)) (node (node (lf 11879686315) (lf 891802890870865956) (lf 11879686315) (lf 11879686315)) (lf 64327672045637) (lf 9150296715071022415900) (lf 891787501197901832))) (node (node (node (lf 42334217805837) (lf 7453223274187839537166) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 7785300018) (lf 1531963) (lf 1531963)) (lf 17114587295) (lf 74774575587336)) (node (node (lf 84628054252200188107194376) (lf 81371645493268) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515697) (lf 14020102025498824769596) (lf 882796797234806822)) (node (node (lf 11544101029) (lf 6272640667264605274138) (lf 11544101029) (lf 11544101029)) (lf 121509793849485) (lf 3375485) (lf 7453151213295266594824)) (node (node (lf 26941189349391) (lf 909817292870205476) (lf 26941189349391) (lf 26941189349391)) (lf 5973401625) (lf 9150422815860589019164) (lf 693631311784656908))) (node (node (node (lf 42884040622095) (lf 765690010166181902) (lf 42884040622095) (lf 42884040622095)) (node (lf 104466222637226) (lf 108859436449862) (lf 104466222637226) (lf 104466222637226)) (lf 1777825) (lf 1157516373229092878)) (node (node (lf 102265185861787) (lf 7305604289999667413014) (lf 102265185861787) (lf 102265185861787)) (lf 14228750533) (lf 3547567) (lf 93469293559850)) (node (node (lf 101716168335525) (lf 891797393312727066) (lf 101716168335525) (lf 101716168335525)) (lf 14027448523) (lf 6862900443329807499280) (lf 693629114908885000)) (node (node (lf 3288703017) (lf 91267652796454) (lf 3288703017) (lf 3288703017)) (lf 67626341195803) (lf 6862972508620426952734) (lf 747674511742386188))) (node (node (node (lf 7674566190327676371080) (lf 78073110872078) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980091061) (lf 2080974) (lf 88520619098132)) (node (node (lf 8117414157133615939724) (lf 747680009703178262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13490512069) (lf 3391789) (lf 107762945048644)) (node (node (lf 3892690987) (lf 909811795312066586) (lf 3892690987) (lf 3892690987)) (lf 14027432081) (lf 8043483061248158040088) (lf 7453250292487068925960)) (node (node (lf 33538661834789) (lf 891806189405749290) (lf 33538661834789) (lf 33538661834789)) (lf 6241869853) (lf 8043699237328807100446) (lf 7453376395475658784780)))) (node (node (node (node (lf 39584029343753) (lf 675618017215954958) (lf 39584029343753) (lf 39584029343753)) (node (lf 855785096552431766) (lf 891820483057057842) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376054863) (lf 9371927876426256826426)) (node (node (lf 47832447000599) (lf 747678909788897300) (lf 47832447000599) (lf 47832447000599)) (lf 17114325151) (lf 2040025) (lf 88521021800474)) (node (node (lf 270361) (lf 891795197779296278) (lf 270361) (lf 270361)) (lf 51132458688581) (lf 3490145) (lf 7231754255613330292744)) (node (node (lf 103915460059277) (lf 90168141168676) (lf 103915460059277) (lf 103915460059277)) (lf 119311307415701) (lf 6862972507520915324956) (lf 74774575988744))) (node (node (node (lf 41784394874893) (lf 7231871352502177021966) (lf 41784394874893) (lf 41784394874893)) (node (lf 67624059232283) (lf 891820483862380612) (lf 67624059232283) (lf 67624059232283)) (lf 106390194915959185433296928) (lf 725160913262510092)) (node (node (lf 119307280490633) (lf 882786899012911124) (lf 119307280490633) (lf 119307280490633)) (lf 2105521) (lf 1720445434923302974) (lf 91267250044961)) (node (node (lf 30239724216359) (lf 7453232287984164061210) (lf 30239724216359) (lf 30239724216359)) (lf 14832738501) (lf 3506557) (lf 675614714251886600)) (node (node (lf 11142112670088899641358) (lf 765703199473877030) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14564384981) (lf 8043699236229295472668) (lf 6272631652368769122316))) (node (node (node (lf 13892722831) (lf 78070828908558) (lf 13892722831) (lf 13892722831)) (node (lf 4094124061) (lf 111058862358602) (lf 4094124061) (lf 4094124061)) (lf 24025546790) (lf 1157533965415399438)) (node (node (lf 119859250970779) (lf 7231862349700968775702) (lf 119859250970779) (lf 119859250970779)) (lf 5839118407) (lf 3375385) (lf 108856349179937)) (node (node (lf 11342766217) (lf 84670583029786) (lf 11342766217) (lf 11342766217)) (lf 14966972619) (lf 810727105280507920) (lf 738665109035188232)) (node (node (lf 11879702697) (lf 882796794617561126) (lf 11879702697) (lf 11879702697)) (lf 67626072629275) (lf 6863008537417445982238) (lf 7453250294686092181516))) (node (node (node (lf 1220629) (lf 675621313469136916) (lf 1220629) (lf 1220629)) (lf 4228341815) (lf 17047339182) (lf 765694402843910166)) (node (node (lf 52228882915351) (lf 765694405528338454) (lf 52228882915351) (lf 52228882915351)) (lf 14564270277) (lf 3473729) (lf 108859436351521)) (node (node (lf 12483657899) (lf 7231871364596804927524) (lf 12483657899) (lf 12483657899)) (lf 6040485971) (lf 8043492068447412797464) (lf 882780298319118344)) (node (node (lf 64324987412517) (lf 93466676052010) (lf 64324987412517) (lf 64324987412517)) (lf 8389369933) (lf 9150566932148176764958) (lf 909804098328018956))))))
set_option maxRecDepth 524288 in
private def p17135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3400586e10d6311743584aa9824a049c0484a9588e211cc13b8413882612e2549c1c903010456149842f01aa0452377c3310629138627080b48d73072456a464b86820b4a14ec47b053a11da30ec04b008e079403d4617812a02441188a7a86870d0c239415f92160e3c48240f382be03ca2f8c15f15510bd60af82f488b7057c22d42c182be0b022f3c19702f9175618d8ab289e713cc30045b9819216e22e9c28d024116fe2df85f7018e185a2c5c58b0baa032c2e9450d843207aa279c61d018e172a274c3470615138e1ed837e89a30e3c16544cf81da012a22cc3dd0701113e2f385df013e15ea223c4a30be10afe19983148577066c09b42b587520e02156c3cf061d057e0af82e709c5057e28681b5099e0afc15a815f0c96111c238846f03060d040d984e9055a05cc27942ad857e0aec15a82ad08ba05cc3564345840a04c2182c3d90619057e1828a9506360b240af86ef08ba1ae2182c50d15260c142678459089e11c423781a3068913362688480860b13341824ad7849a05da266c4cd06ba11da56ac1a302f92b4e18d830a94d70c441f4454787b20e02268c52d0a8d115619c8314860b29ac22384d1099e116422a82bf056a118c238846f08ca0c1419c816903652b461e183bf05c91a6e1088abc8d331a6c34c82c0959f2af409c4acd90b20bac3934acb87062b261e7837e80f30ddc03c4ac785ce0b52562c013001a2112561c3f105992b0610881ea957f0bdc1694abd83e207aa168c2e705a103ce06c812501e6116a55dc3db061d2ae618182d4956f0e0c1bf4ab5829a04ba558c4f105452a9e0ff8132954b08dc5384a9d837605ca546c3db061a0dfc18d838305ad299610081ea8e0b0ddc03d46e5841204ea368c1f103d91aee1c882cc8d6b06d40b9403d80d200f2357c1ff03d5197e0fe81328caf092c321c1ed02ea07c40c1813a8a8b0e3c1be44f98c520e1c21f41bf837e13e427f453b81da037229ac0f901bd14be1a3830e8a4f07c4099452587b60e02291c0ed01291486240852d0a3503ae08e80ea89b3047c26c4505823e2a9225ec4c7154d03a608e80e881cf04740734121898a12f2037c12100dd01ae090806a816f047c05b40b5823e02d2059c11f016512de26384b6896b131c25a448189961202276c50509d9141e290850689e31484278450b8a5e142a27cc52f09f1147629a851c8a1f14d428745138a76144a22fc5450a4a117a28ec52708bd10fe291843e8a37147421f45198a3610fa28bc519087d140628b843e8547140415144ff89fe0a8a083c11b020d01b6090806c8213046c084440f899e103a03cc12900f116ee09085ba890b132c24242cf87860b3a0f1c22f03c50dd61ba8a8c89fb08bc357407d825201f203bc12900ed01d6094807480f704a403d40f7824a03da08bc123022d045609181148973133c25c404384f2010a279c4470da105460a882a309fa14d4279451f868e11ea281c2a3087e147c28144fb89f60a8a314c2a30a0a140a0afc15f153917360d1817e888f134426682bf0576299423b8479068e06d40e684470b9a195c232865f02fe000c0b686290336190c354c06900ad197e2688a65099a11dc2e6846305ce1ad435d8347046e0b841d4849d0c5f08440f745cd899a11e40e686a902fe299422e865f088e1344231846505ce052c3728169033618bc2e680208dcb0afc15d8ab08d53133423c845d0dca1c1411b817903da299c0f8813b0d512ace1e78316888f13442668455088e0aec156821f07621272558c00302d92abe0bc8470955b03ec02c407983ca01e2555c0bd01252aa61ba840708b5103e20784b8954f09a425a4aa5876e027405a4aa383fe081445844d984520ef421f84d90169192e26882f708c5187e19980468b9b18bc034864a89b7148426d45bb83b60db403544eb8a4213aa2cdc61f0b9a16ec066859a8c3f2a8c2f880c90c3d2a8e06580c70c052a86128817489cb148427244e389a2118a26cc4e30a6a146a269c4d309b113be2a284ee953f00a40558a7a953b134422c8455060a118a54dc2e70591137618182d282bf13440af846489af135c26e44e989a2056423244e189d214ec270452d89a614b227ac4d709e92a660b48136890b076c1b684848a7314ec29c44e789ae139a54bc00914f52a56267846e95270afc1568013001a074a548c205026513de1ec837e88671334219845a83c7078c09a816c859f0dd416740eb89ee03aa286c4cd08f10e7621f850d073929e621f8a790a86145a167c2cf06090bd61b8842b15160bd422d8311151f0f0c16b4a8d859e10341a24a8b880a101c16b4a89835604ea17ac37105ea116a543c23309390bd617a8366950b09340f7451f89ae148a27bc43f09d214ec28c44158a7613da021c125082a010c07b450d8a3214ec28644d589aa147c21f45098a4214222a1c5450a852a0e4dd83db136d2a0612789f48d5f04d4334c2730415199e333866905811ab635686af058129fe1038157027129f60478095078e29ea336c66b0cda0b02061c1270796030a53dc127018512fe18d830c884b131421284be94f3131425f4a778996120e24182a30a5a14bc27f4a7585ee0b92539c19b008914462a2851094e306ec0bb4a6f81f6034a535c4cf14d529b61c7837e94d70cc42374a6981c6022a533c1ff03d9299626681c908f1) (ReplayFast.packedGroup 6 0x125426b822909fe0a8c26984f100da042400b801b013a16f42e282e3059d014609280b509e604841fd85c30246111c1ff85bf087216cc13084c701ca164c14181270aee04a42aa811900a222442d6849509ae08a427f84d30a1601b40358017003600bc2de8375059e0c1c16c8352824313cc09081918246049422384f3016a16cc252859b091a08fa090c125016a16cc13084c70246164c14181270aee111c08c84b50a6e15042a18629044608a42d684d7092a166c213812081cb049405a85b3025215540728446816b111c05a80c7024604a42ad82870542099c12481910c0213cc25e853d0a5a12142b64191888e02d42bf80c7050e0a841338b3709ae0ef40918125050a166c14085d9048e04a42ad825f023215b41b681910b1611b42fb803308020edc29884db0a1213540358327069e11d42fc43b78252048c242855a83230db40188191082a14ac24042a1888e02d4265856c850f04a40918447016a031c2ad81db83b615b2133c123088e02d4063825f0afe046409282b308a2099c21d83b7077a0eec2fd84d70be6124c2e8859b0c522ce425c85ee84cf048c22380b5018e15fc0928267044608a42f084d7092a166c13284f30c0217bc25e853f050e108424b85fa850f04a40918447016a031c2ad811901ca1352133c119016a097c13384ff0a5a04a40918447018e156c2b5856c84cf04a40918447016a031c2ad80e586da15b205ac1290ace02d40ed8618816b099427986190806131c07281290ace049c2c281230bd2111c08c8125016a0db426b8287090a14c4299852d09b618a42b482230c0a128c23084950c2a166c1dd84270a35099615984510971039622381290ace049c2c282a104ce039413286070c1e18642c0801909fa18122c0c1290ace0db403784db0a6212022b6c123024a171c06385fc8ad30064113806f01ca18a226bc44709ae186a279c447024604942794565850a048226bc123024a17fa251c4470246049430985df019216aa24cc2f70c95111e091812501b61264347869f0946072434684d7088e1a5c18c855d86ba2c2a223c2b905660af4155844689af048c09280db09321a3c25181cd0ca6173432082b308a2135c34b84b90aba0674238455d8d221a7415c812902460494159868b041607fc2ee855d0b520144019830a8ac30d3418744d782fe2cb40ce8123024a036c349868b08ae0ae41598451057a0aac34e869907461a44105838f03fe1842251c123024a036c24c81810d1d1266091812501b6126434f856d08f2048c09280db09761a4412684b08933048c09280db0d3e04a409384d709461a4412685570932126c05685650ac2028433d44d78ada048c09280db0d3e11e426b8621091a1a4412681230232049409385d70b02167c20e83f70ad1135e091812501b60ae409182b3057a0aac093849909361a6434880ad07b2093433d8697089e135c02786528adb06d4091812501b61a7c56b86908ad7076c24045698c12182c1de852183b60db429044d986720c5a251c123024a036c34f81290566114426c84b909451366091812501b61a7c0948567049a1a42251c4d9094e128c2b544d98ad212a42b644d78252048c0da8b16888f0f6434c428d800a1a32134c18302fd041608284a7094a180a082c4470bd1040e0928123024e15bc1db83bd0b22124c2cb40ff86da17aa07ec4270ba502d60ed83bd045209a407e8105020603fc15184db09ca02d207ec26908060db40ed83bd0452140c21f810101fa135c2dd80e309b10a1e09185e9024a0a34143859b092a184a1b5c4e509b60eec1b545d18246089c23085d0967315240904b378246049413f82850bc22cd624a859a86d7006c1b580b701c601ba558c123024a033406584a70b31172e09481230aae076c2f545b7824604942f680c90b6d16e609181250b7117260918125024e15cc064857a816b16ec07180b4847f04a408c8125024e16cc2e585c90aaa15dc2e3823f0492131c114848383b60db424145ff8b92031c2ff4601818e100c300457f82460494093857f018e15da448c09b04462ac408445ef8246049425484a509e516e62dc85ee911322244488391134d22261c7839311112cce0c5812e9663047c08d83ad0149102e20580f680fb079403e4b2f878e0e8a596c331062d2cae13d81dd83ba06ca594c31706de0c62593c38301292c960fe813303da060c11b817e96470e441bf4b218dde10ac18b4b1f839211ea360c45d0d812c761c7867695b3049409182b305562b6258dc3ad07012c660948123039a2c5e1b08066962b08dc06b4b13811e19d2588c0130d792c3e0948125008d2c360fe81ec9617117434a4b09835e04ea583c46504660832582c34d061510de21b811696070f741bf4b01835a069c16041a5834a06ac1604aff86c20c5257ec3ad06f92bee1c1809095ef064c57b4af982b208cc09c4af7833205640bc8149051e04e411582c095eb0e3c1664af387920f1416a4af1862a0b5c18b82d3078610ac202837108b52bbe19082c895db08b410f41df82fe05f409b813b045e09ac14881df058108be09d822f026d05960b2813895d701a40104ae9826e09cc09c4ae782b204da572c2eb05912b8e1ec830e95c30604136817c95bf072456e8a930526003c08b4add886a10dc23f4adb87320b2a234c15908d12b6612b80d69567)) (q (ReplayFast.packedGroup 6 0x138c0698383072227cc4de88d1096a143450e81f109ae024c04a8139027608d4003819b14f6112c07b41d5884e138c1c5838501a61c6438b89f30432089c2868525048608e40f983ab000e1e8c0a68ab5028e0754284826481a70f6c0694555833a0f6c2138a5b01a7093c06943ed844e08dc1348ab4833b15541f68a55033a29822a9c169027106762a9821903de08fc0f5824b136e07c450b819d02750fb62b3835d018a0c541f680fc8acf296c2b2c38f0205156e00688748aaf0e3c5814555849e0f740694553802627b22a7c01310dd010e02183168a87047408f80868a83046c08f80a28a7b131426384ac8a7306d423c453786c211ea299c3dd163514c61c881028a5b0684295c25302fd079e0f3807a8a530f645914521849e089a28dc1a30a230ce4239450f849a089a285c1a306851026204846e81a7034c1c04509863a140a283c32106190ebe28883ae89ff05140f744f5849a29c20ecc2ab08a20acc12c81d889e70f6c4f644f1952a04ea273c25114e113961ee84db849e29ba26bc1990dc90c4e1e7831b0625134e0dd8acf0296051a266c3df0619132e1a3831b062912f610089ae896b092c113425f873222aa075c25f01d512a60c186b4894b038404b441b8162106a069c0d3014207ba1adc31906b60c5a251c089013e0df224fc24f1421125e1cc82cc892b08040f644938886045a248c11d023e02121cdc50f0735123e0c58132890b09e40bf448187221202241c39315f912061c788ac88eb0e44143446d85d61d5a230c45d130902de0fe8130815328244b4824b144d029621f80a50152139c05b4223849a05d205bc223016d113e10283930111111e1008088887b0bac56d443b875a149221cc2eb09a110de17583910595109e1c784e2883b0e4c1bf441b840a0e640444415871e0e44461440381da02421aac12108b60d5418a440187462aa21fdc44d081a18721fbc29508fd0fb618c83150852101c1f6435b86b604821fac0450e0a012a13ac0e101a1076e13a827303b60ac413a827300f601120aec15d02910fce22e886e87af117441a43bd849605d21ddc49f094229ea1dbc3ad06eb0bac1b6c36d06360b221b6c31706d70f3c1c041db80960ddc0224121865a076a07fc0ff02410d5e0938125011d0d4e0f0807a85bb0b7440781fd10c10c9e0a5821102910bce06b83ee85c7072457042dd83fe081440442a1875a0a7e007881e850f0df416e82ca85070f1c0474281815e024a133c357065a0c52132c3db0619092625d84b0848f1174423423f84321aba114c24b14cd089e10c81ee841f07fc101c24d03d9077e17582ca83b70cdc22d41d987da00620c8c1ff02a7093c0f64121901a0e6443b410995a20e8a082ca7b01860f04172410182020c52081c37f079e0c5c080c31b059903fe1c78391101d03f617280e586362a6a066c195038605f2065c38f15f901ae1b7806a816b0cc459040b3833a077a037c1c908fd01b614f843680d70dc41694051881212e2027c271097100c60d781368033048c0928447009e00c406580cd00a2006421c843d04ca166413084b50a7a14b409281290246153c2b5859480a30acc22884b91561006600c84c9088e013c01880cb019a048c09381250ade0ef403581290a9e0464028406b82460494159845107ea12e42cc40518a421652018c04f088e0acc228805107ea00c2028c129024a013c22380510192154c2da841d003217241de84c902321482028c5cb009e048c092858d07ee04a42ab8019088e17241de84c90232014429085ea80a3111c0278123087a01ac09183d7024a16341fb82b308a214ac29c84bd006312e42dc4019809e111c094812302320494093805101920fdc06585570af617b400c84610bc603fc2f585cb0776132c242853106d61354111841b166a128a00cc04f088e014406481230196173c223804f00a2032c0938123019215ec0948557003207642f6812501fe01b403780310066162c2f2846d0b721234248848f020a113c056868880db048c094855701fe076426d853100d712042f54051809e111c094812500a202d403585c90aa602cc036836d0b6901b609481250aa6167400c81d901ca01b2059c129024a154c2ce801903b2089c091858d0572046415980fb020216d42658485090614c429984e509ea02cc0a9807f0256080c10785a281cb04a409285530b3a076426d8531090216d2035c04f088e048c09280cd00d616242ca8123024e0494223804f019a15bc094854f00320764113811909960db424285290a6214cc2a184db09ea01bc0a980e50206166c254856481cb139411384d5016e0fcc1f88a69025a00fa05ac447009e014423080e50252048c08c81250b92154c2c685b50b5e1074265836d090a0eec00d85310a0e135405a82f281cb013c2238129024604640928127019a153c2b785950b1e132c1b684850776006c298852d0a0e0bcc035851b016b0fcc561406b809e111c09181250836105c2cd84930b21014609181250b6e03342cb404f888e04a409280b50b6615540ed8265016a04940918593088e013c2cd819101ca16cc07e84cd0ad9013e0928123016a164c094855500a21704035804f08ea1682035c0b5024a01442e084f302420fec2e18123088e0ffc2df84390b66098426380e50b260a0c09385770252155408c88910b5a) (ReplayFast.packedGroup 6 0x96434983dd0ded0966379837f080219c41c986f4837f062c01e411987be29ba067c57d0a9600cc2b7404d81f6033a00cc123024a006458a8019009a160c1e780e3023206fc591866e837f1624092812715f6040a08cc589062a046409281270b0a0dfa08ccb2301920e041d6835d0ce5038e37381ed03e2015c1ab867480af0804386404d8032032436e804d0d6e165411b8226809b004c005865d009a1bc400c86ed069a0ab42c1404d862e0f3c18a835d01921bcc58d86ec80330aac1598259009a1124228801907de06040da8315068e032402b8691155a169a02bc2ab05660964026844908a200641f7831500ae038c587865081c700641e78b19161e032432084db0c79015e15582b304b21124228801907de06040da834701c62c64329805700d2188c2ae828c81c703240da8347155a038c1278b190cc1038e06482271632072432a404d88ae0ae409282b308a20af415582570b5206fc10683a715b2013414580e30db61a3c33686d9049e12ca071c125024e166c08c869d0cee038c2d885730106168a08cc59b023216843324119824a046433c84b381c60e642d8428b824a1bd436586930ce208042cd80e30b4501360268b0f0c8d013656c845708a206fc1d382b3057208342d482ab04ae0134587828b0c9d013609481250cca18fc33c866b0b3a0132145c6510b4a19120dfc2b30556095c091812501ae16a406482b30556095c00c83cf05720af42cf859b0b0207b208cc0c90032089c1e784af154229bc26384b3030e12c4064811902ee2a141458215037d16a615982ab04ae00641e780c90dd61b1c2ca869104a229bc2d3cab30cb5169612685a187320804306459f8db61a3c1278a6f044e196400586ac8b3b060c550459b8496093434f42d187060b422cbc1c902f9164e0c581728193006c343801b0d02165c2c9838303e20324342459987262b222cbc59305720acc554820c8b2b048c09280d68b27006c342801b0d02006c1ab866304020e4c064c37f079e032400c458f831605d200dc01b00221b8400786b08b07048c09280d88af30cc416943eb83fe154200dc00f0af2006c15c8123024a0acc15e82ab03b2035c11b86d106ae0fac22e866687d708041f545798036003c3604571879e03622a8c14d0261006e2c78123024a049c00d809106ae0e0c0f8837d07522b04056401b8036004433940c785ee0b5200dc01b018e0fae091812501ae032611b81ec8037006c00886948037163c00d80c784020044380401b85660ae4106845108ae0e940948125024e031c1c883930dea1c040038639019215c42a8801b05ee1692064c4490252048c0928451024e020407185790c9e032430f83eb0b05031e09181250b4e176c06381ec8b1f004437e440188ae114420041d9889207622c6c321092d162e0ac814885e71124091812505661144155825705e600622c4c4490246049422883e901b116161c186d1012d16060f883568aff048c09280d900320acc15582588af70e7c1d0845a8aef10341d2456d86420b3228bc51314b20f7c4b6451387b60f644b843e38a2e144c1f1427984f206ca2b5c003022d15a61ed80ce82c3064c0b08136882310441d245558706024a284c1c502b60522121c1cb048513ce279850907b60f745244509949a0f7c52244f392d225941ec8962895712ac49a893107b224ba255ca8307be0f744d94485890a27c44a083df13d1121624283dd07b224fa242c4f3128910a624280d684b7096c11284fa86e7056409c405f808e0dcc02f861c811302c4044440f88e611bc13d840e86db10141df842908b50d861ec84aa84bf095c14980d881fb0e3c12f401788ba159400b80fd044e093452d435b83062a7200bc01701fa0db4507838f06b604061b0810086eb07c4286436d87aa005c1adc099027a14340f8813902d200520b8c0ed07e903be10c8374802f04f422e80fd02e20db40b880ef002e03f4284428381da0a0c291426984d20f9c1ad45098132263400a83d586c2073423d417181fa05c215ac3a905ce0b920b8c0ef04320ad40a6813103fe05c450742b5829a07bc11b8181036a051a0b8c14d0432089c55a8171028d03be07780a50756001c3a5862705690eae0818281871e2792077c0ef05020eac003875d044e09343b543ab931a0db6113824d13610a0607e823f050208fc10c836d141e0dd628681bb028e04b454e436d847e21ba077c0a501de0db400387490c4a0ad61ae8319062a0f3c1f382f9056a0b9217cc2f90be10db607783558aca26ba077c0ef01fb0d541d4835d01fa0c521aac35d06d60c62077c23f0502026400a80a5047e25bc29881030a1a089c1c181f1046e06040e581c30e02230c04a8aab01de0b02189c0ed01ad0ba6118820a850300043ca426986b60f941aa424383860b0207bc34d1575034e11b8a92814b029406980f70196002c21d887509ca2982052c0f701a6090c00583ad06ea040c1c2838b072215941d6863b0c6e1cb407d838106da0f540524243800a03da11cc3470625067611b8269026503de06980f7019606741d6845d06ea1dba11ac1f1050107562ea82c881ef034c07b819d819610ec22e89ea81ef005c0698001075a040c2988381071e0e2c1c283cf07aa2cc418c845d068e1b0c42382e101f6029617480a481a715540098555033a075421380c50132))) (q (q (ReplayFast.packedGroup 6 0xd9e2bf806b06cd032e180896312ea032c00788d88197160c4b580cb12e516160c184728b07004c180457f898211e2180c93f0afe001c180457f927e25642c1830112ee15fc059894c8b0725643aa893f125e0fac4ba42af855e29f22bfc4f50afd1606542894c8aff0034414430188ba25aa0b2c20702c90bf618082fc8afb07f4101426f84de037a158c2a90562095a2bdc26b04ad15e622e8a1e8aef0f641ef895a8aeb11744cb449f869a0b821d2c3d905ee12fc169435d8402080a1a9c37706a5094612889f7093e252a128c35d06560944517435d92ae09344b8433584021432195c24f0496284213ac27501290bf617e8056820b02540828090852f0cd41958056815302a414b8251049a255214bca8112910416118810484f71f241c787c0824f0d7423b829706320c54093827a852f0d74216831882d712840b58464851f0a5c147818082ab05540ab803286e30cc41b88b2d05ae2a2c1d24573923a0e3c48d457185aa15dc1694223826e060c111456f8402114a264c5e70065131e1c782868913131c26484888ad312ec162828684e3062c55a419f852209c203cc19f02fd0106020807880ef0ddc03b450188f611cc1a38ad2803705f400d8066897b23944988a6f1071128e5948317066a015a210c33315fd0ee61ed83dd14690ec625181ea85370aa414d4081877202020b6c2af02d90dbe210840706dd0de60058ade838307042f3402b86f200ac0f34129876204a21e0c24b02ed0efe1df83c0875f15541c9839914450da61818a2d1546265a16dc41f05b50c0e18181fd03fe230a181c4bd11150b6e1da82db06d20ace1d78500811b0fc4159402d86062ae42a98169011a00b225dc4bb050d086e10e821b00650dc61988a8f0af102d619886ef016a0b5c1698371034915761908af488930abc0cf84488ab303b402243a7804602bc1d3403f807e0b340708b26898b1314440891507222492262c4c510fe0e6448944c587260e3c43e44218886112c53542f58842131453c40fd81fa0bd450c4555916a22dc1c788ae88a7223c46681ff11690ec6222845307611536076808e8a970a9c1578256823f047c36a411b823a046c2b44363820e0c52188c3630621047e08f867f0a960044366454b823e19fc22e800f0d55047e59886cd023e046c05180130d8a086435544ef89fa0522200c1db04150a66147829901ad0a6e200829b01ad13ae104803289c31384019821d0b1513860ab821b0291137e0cd8ae689b70f64536416382c604da02ac06900a912ee170837b061d0dbe215836f00ad12ce15282b103a508be117801902f912c616982d506de0692243c0d90186037222dc0ed0a76003406180d8889305fc0be825504a6112222bc2b1056e082a228c9ad03fe295a039c073008d11260e0803287fb0cf426743c187820242083c0ed00bd039e26f84ef020d020604083fd09c2039a013c379004e01ea219c46f165611ca138c271006510a617f82d484f7123423142779486093450040c38526045a014c0290185006e1bb801a82db0ac413b827b027605b2200c26b052200ca1f7c1ed06fe121c25743a782620b2c0f8855487371bbc59680970af10db618a8097062d029e19980a686d712c40bb84bb036a11fa1acc3c906e2015a1abc1a505a90c461ac805685f322244d289b90732223a07ec0fd140a0e4c45242f58902281a179c8c903fa28ca160c8b903fe234215ec7b9071e1ef2151c2a309d6039a15cc97512f20f644be42b3882e0dec1d9839b0a310ab61ec850684df036413782568557094c214428b84d21d7c3b482010e6509a61348787040a1cd2134c1ff03fa1ce212cc2fb05a5090e4bd824d12b507661a68ae28033006412141a5803215ea094c01906d9049e00c82f8824b0064134412180320482091c0190349033e00c8b008167006405940c980322bda053c01915e1028600c85f0812f006417a407d803210ca02bc01908b500ce00c82c08037010403e40198036076409481250032187c2c4401b85160064198801b03b2048c09280330ae2025a019c1d9024604942b8803301921b9c1d682b8806704940938057070200ca02bc0c9024a049c1d68033806607c402b8b12806703240f6850d046e2a4c35e401b80361934053864901920eb41b5857e8037029c00c801b08ae11240948123024a0bcc2bf83b1079e025c37783470142033c12c85f50b2200cc2ac425981920eb404f82ac819f04a40918125024e033a050c01905a60b9c094812704b20284155854c814303241d680a1055b1b5c3898a850dcd0aae09281270aea00cc2c342598192027417040a785b2025c1e7857e812f029c12c86e1014e096404b82ab0ce61bf41c98700812f029c12c82ab0ce6025c22387008557049409386fd156e024204bc0a704b203240928127013e1b8437e81eb03e20dfc1c18083012e19ca146cab705ad096614581d9003204941d4812304b20362053c1250192049c1568007051a0ae415980a701620aac55e808e814f029c06442b987021b9a159c2ad01920e0410c8b10855b0e0437e42ab870219d2146c3810c690a2e224845107d215fa12cc2f705a60c4417240e387062bf200cc0e3080215fc1e7801904b20c6c5918b1d0599038e091812503b2035c11b80e2810b02c4042404f809e11c212cc259079e048c09286f301b2) (ReplayFast.packedGroup 6 0x17ca2ffc6b90bed17f652d8a59014e159452145f78bee004c2fe85e3041e1fe22fec5fd002628340ce8a568bfb004c2fc839b140217ee2b28a0e8bf307242cb8181030608dc0f78327025d17de00987fb0bee284424781ff14b517de0ce8a5a8b6b02944404275960609d422c436d86360db2208c64b068216d417f82d701da10422f9ca6f0be517d65338a408be7299c007891c8be307fc24745ef921a159448245ed8706025404980e1015e00ec162801e8bd7126451145738ae62442292c52505be2aea2f3c9fb0932284a2f1c24d0b1d15862b0899a8bc30c8457245df82260fa22eec25704d60aba2ecc3d91411028e05880a28baf062c5504059836a0162223c393088d158624c89b287bf0f7c2b0453580ba156228fc44b08860fa202cc53500b113262ac805b062510062918403046210021f7c3d907dd0afe1998107057d12d600c84c886db0db416944a184d207b224dcabf018e0c6c1c1837d07520c2c1a38a74837f0c6c0df449982f612d44dd849b09320c1c10c8521044e032c11b8181036a072c0e18147029614b423284a1006512d62eb817b896a126428f814d07d605ec10c8011124905ee0a381b502f5147e00385dd0b2112d624c8013033a27ba24dc01111c9126624c8991002626142ec84f5137512662ef8013000e126424d851f0bc1126e3ea818b0bcd126624c85df0026178c24d84b50a3f0fac1388802896b276c3ea8321031600f4562449b896a004c2ef85e30a3e126c2a881fd08a5126e28f89db113a07f424d865f1139147e00380ed001a004428f8551156a07c40c185e994fa0adc0b8451f800e147c0c185e7826607fc4f7451f801a133c2ac831b06a6147c18545e588be096a2f1c0070bc31db43d0824d044e00443a145df8026271c00385de89ff003442944b5860e032c00984ff130a264400884b511c913fe18380cb0026001c2f0824b09fe0c1c0658013000e178456285a3045227ba2f0c9c70bbf1de41f58a188bbb07fc3cf45db89ea219a2ecc00d1071175e00989848bab089c40e45cf824e280a2e5c5cb03fa173a219c433082611c22e9c8a9040228522e8c207006505ee097817b03dd173e10089868b97221c0ff889e8b93081c09c41a98352009a2aac349069e140a275c4eb027514161a3836a835b11cc23781ad0971108e126864287970b0c2aa429b854e0a6a151c3cb153d039e211809d01ce141208ec11d054513ee22f84fa8b8f07f416045bf8b7e032a2aac555075e0e4451b45c5801a28fa2e1c1330937126c09845c1801a28022dfc24b09ff13fc1e045bd801a29022ddc00d147916e623d84a908e516de00387828b6b192c1a082fb0c3916ce00889208b63164c0a08b328b5f148c565853a807f0c8401f44a583e202bc25245ad8a4615341a08b2e8b5707f42a845a9800e295a2d3c0070efd169600888fc8b47092c5384595802224222c4c3011539161e1c180c68b0b0e441c788c88aef07f42c8452f86421aea28ec01110d90f3616482cd05ce0e0c1e6446d93420294470437b8726022a1b8c12713190ae6093883484eb0e0c1bd8274833b07fc0ce8a66807f04cc0f8803e812f0ccc15f8317012e0b4a143c0030f29094605a8370848707340be40cb8486094406582b90aee004c00581c9050e11b428e852f03b2034c4be452f905a1614409451d81a625e228bc00b0b0d11b628b852e850f24d4498892d03b22082069c0d314cd090e143825101960ae4236851d0b1215dc12185950b460f6458d824d0b49168e2ca897115fa0e0c16b831b160a002c416459591ba235c1ec830f00160d3440945778b12032c15c895b11a6257c4ab857716351476065825112a6004c4a5894f03b2002c411446d84a2032c49a8931002624b4571800b069a208215cc00f04a1067e0cf8470840b0814044428784a2032c236828712d2004c4b081d90b290a1e236851d04a2003c143838f11b60ae458d451d84a211b406580130a2629b44b745198a3a146225dc2eb097514be297847a8b2b002c413446d92ca094449880cb0b2a004c4b686b90f7a00142368aee8b2b253c4ad82438486299c4bc45898026094606582510b2a16244a285a187b213dc1c184bf05ad1656128893b019616542c4459d819a00ca2cac94509b6250a2c4c2511281092611b824884a30944065859d08ba16242d0851312ae25bc0ff85510b29168600385a1074a032a2d0c95f0eb60fac4be45958ea612fc26e4589926a0e94496425184a224ac4aa89670b2a1622128c59d0196168412885a30b4e11744ab896f03fe2bd40f68321046e17343dd45a78196004426d895d11b6001c1f687588b4725f42cd895e84a316742d080cb0b4611744ab82510b4b299c4b745a38b46003426d895112ba13d441545a392be25f40ff850d002223722d0c4ab14da24ca2cfc17f046e299a2cec95b126225e42cdc1ff0b2116560ff8551000e1d422c8c131028607aa2c4c45d12c116161d685468b0305341a2449b8296060c072c46701ca11ca0bdc237030605ea180c31b0b09087624d847881970c040658589042208744ac859102aa25dc2ca813b033216022cac5890d3625622c8c58912b2084456780ca8b130c0406581590602032c0a481c912ee253411189588b07033c27840cb925e032c4ba897712b20c042c1800b041e25342c3c1c9163e)) (q (ReplayFast.packedGroup 6 0x56e0ce8a0880ab06743b9405180a201241cd8043018a015407a815b15ca077c18d823d14c609340f68b0d062a041c229423d95ca0c6c1c88315076e041c007888082b71e8c19c8455049a041c25040f5949e0934542817502ee2c341088183036a056c45e405581ce03d402a8a630bc6200a02ac055076e003c3d940f58e42178c3d140e7949e178c3f9405181ce0124021839b00a208f40248043073603d42fc8ae503be0c6c1b18480847b1e7c3bd878d089214c439c8189001e0e0c57e874480a30144073c5f91431014602880c501ea01542fc87e280ab0bac0348aeb15ca053c23a831b003e0c541a380550d520b8414480e681eb17e4503405f8fba1aa40f58131036a0c9a028c5f90ef5010e021805f00a21d3c024895d01ea25540c8c43912b503d641280cb012e0bd43db405180be012402880f510ba149442f40fb85be0e0207ac05101f502a6007890880a3017c024839b00a22184130885e80a3017c1cd8043009202a4511878502a60bac164831b03be0e0c05787ed09b2099c30e80f500a211ba057c0690316123c01c84a5003d02a605780a909b20f3c58d8190815305bc11e84390fce02a42c7423d8fde175c51d40af8f0e131c3bf404380be02bc4a380490196256c4ae8597001e060c4698133152207c40218884815f017c057884b00be012411e885d10be10ec0078818847b017c42f805f047a0122130cacd09a2216211ec597001e060c40c813303e2010c16e40af815e03ee02f804901f628c41ef8a3881f7012402f800f07722c6c48483df121d02be057805f13f601244ff83dd1636003c47c40af8092017c1cd80fb015e288c35c81c105d61fb4575814b03920b8c11e40af81f602bc2b2800f120a14cc51340af944a02bc1d68191801e17ba0a9c3cb03bd03ee3c28597001e060c39f813303e2010c134405f8bf2017c07d88231056083c41640fb80be17e402480fb0496299c43b887b0542116207dc0fb10a904b6007881681f7064442b4095942a2864037877a80bf012402f80cb0bf20254114824b03da07c40fe80fb14ba0f7c53140fb81ee092c11488c904ea298204ac09503fe054c50b80f71435025650a80f71431017e1cd805f012a25944bc809b83fe170a04ac05f073601242fc80950136003c07d82eb09a20edc46d40fb91aa2bf458d83cf12ce17c426c82bc81371d442b28758812b1d344a4843912a1017e1cd80490bf2003c04a805f04521e7c1148a4b0136170a02fc779140a23fc57280fb06360c5c18a83cf068e013402a80e100be1f8204ac00f012a08a412581ed03fa0984131809b85d607f4114809b074e04b41de4263849607b40f8809b04ea293a130c78d014a1d1204ac00f04c202540ff815308722822130c73d014a1dca04aca07014a2402021c3ad15fa0e041c183cf00860252057c2eb15ca132c170409b917a16d4466408f8f3e0bac525406f869a12ea024c0050092004c4cb800f11c2098406289b100de263412688350ec605dc0ba81b503062a140f6821103e205240a5808f060603b42f4408f931a09340bb81bd0d4e2a1410a86a5036e05d40f682630c5214542a481f10f8601a400e8303015e027c04d8093011e01541c180e1068e10941be803b06d612b41ff830908320f82130c049002620d4496800f11c2265c4d884e5135901be0248013135a01240098261135601bc4d84261802601244d6804900260e6c12dc355134108f610d814881b70f3c03486a900a60c2407c803b01c2036a112c0e101b1062620182e90a45012600980491456216c517828513ee062451483d90dbe1b8c1878381068e0d241a784f7061a0e0c1d983f90636135429f82d7143e0e3c12d84b704c20daa08ec0690316164c2c7848f166600f401c81b7037a08f4112832502390bd60c5836d00790a160098049031228a4515806f145d06260c48013009228ac0098049016a287c124c565145906260098049145628bc4588189049228a41ec8284849327dc51582490a62287a124c85b012e1fa436f86e3027a164c2c7848f166606dc0de85e48313004c0248a2b145e0624514806f87b20c3c1a381c900de09240c041898092004c4588a2b03120f3c142c41d145906260098049145622c418b831b0d762cb450f415b8292056c0b84049802601242fc884f10e20934533886e830b003c47d4049800a0612015c02b009106160c48013065617e40c28285141a09340ba8177030606d428042858312004c19585f9030a0f641878347050a09341b5428589ee0f6418683f907020ecc187834f069204f408f86cf0a31096e1ec8361095e0a1417a4189802604f419585f90712061452c8a11118a003c48f818904b6290c05280cb01da170c0f885af14fa0a9c2ee425b94b22a3420880ca83131c2438387fb091e163c2c98b3308be09040db825a830b04f452a86f90df6282c126817502ee06140c481bd03da07cc27d43898bee17cc1c4857d14190e260fe83d903d604cc098830f0442075c1a4834f161a13dc248824d047609141c4838d0d9e140a2f9ca590f2e17cc52d45f794aa15f450545f3872607f4044800f123d0cae00280130bee17fc19580a70bfa0ce422a84d9079e17cc30081070c06299c126841d114d180e1078a0c8c03083c4a545f392de295c5208107082a040a195c5ff002617dc19584d9079e) (ReplayFast.packedGroup 6 0x128a02ac1a50852015a027c5cd0346142c02740498a1200ca021c42f022d00e6021803900aa265402480051336021c3af4055808600e4418899b00920e6c02a40878872267202ac99903b2267a01cc0390086003c40a80430072015441b804910722c6c1ec883c80ab01240218039000a1c8c1cd8833107210e441d40398072010c0248055010e023c4dd89b313220d34185824d060205d2047c06f098e26d2043c0490086015404389b3069a0c3c05784aa810f012402180550072003c002809b05d6021c1d68439093e26d2043c8e303b223a202ac049008600e402a808713762644126817702ea001400781b503061d9c1758a8503da084428481491372052c2b78aeb011e05c43e34087810e159400788e6810f00142b283b70ed10156024804300720724171800f000a060411b80870ece0bac02a808f83aa12f2043c00f010e159447340878392060411b800505c602940438255011e18bc28440878e9210e44994039808600e44d28049008600e435186a1135207644d1800f000a237c3b083ad09ca24ac057898b049a05dc57e8b1b037a06dc1f883cf07a62a140f68319134e08540fd8347070e140c17682e080ab09540e0808e8073001401c8055012e012402189b3069a26ec18784ab0616003c18d88e505a60b5c06982e705f60e0c4c882e10c3a2a1404f80e101da021c44740558072025c02480430142003c054834d15c6015447440a9936e238c4c7824d09ca032c57e838303da07c429189b509062232050c00f014202a447140a181ee0282054c9b709ca028606980ca81371dac0ec87648073010c01c80a10ece1f1c024834d060e0b6404d40a180920d34183804305b22b8c3e5876b01371aa40da836708f500e60248043073626dc4d987c50eca01a401c898f049a2a1400781770422238c0da814915fa052c1c18ac715d500e6024804306f2003c2cb88e30306139458d803901960f3c1124043800a010a037c34d0ad22c12028c341029d010e028806f10be010c431804907b2003c58d88188087014403780490e4e217c021885908722182021c05100de217c42e80430092003c40c83ad01520b9c17f809b068e0c6418a83e7014102a602480e305a9026e1708048812b01b4189406f809202a40288043012a026c17582c915de0c6c03787ed08e606c4007890b146e103c20d8189116901be0248051012a02a4037809b869a026a07fc9fb071e27f204ac04901520d3404a805114462b8c51340a98092010c0288095025a02a407f8a31087228ca07fc04900a2010c07f84550672041c0a940ff8092010c02880af018a03fc3748a3714721fb44fd800f1216106c08e40ff876e003c21c890c815f070405740a99442288c07f80af13ea02a458d83cf09b20c5c0df87e6815f14b40e480ae825b1dfc073c785098e1e1a054c00f1209026e04d8784812b0124028804305b2025418380a9146e145c4fd84110fda062c0078a91116a03d407f81b304f2039a07fc1c5043a142207ac47308e22a54209827d055d039e13982ae81a7072417180cd015f060412a808e8153012404a8051069a003c02a8ae3121d0156582831b00a9026e5718788812b01440218049073602544fc80a914621e0c57e838308220b5c0df87ea812b0b6428b408f84360574019405f85fe12c202cc38309ed01561d68afd05a2127a028c0490086014402a805900be023c04a8a67049a21e204ac059011e07fc099813103d6123c0468183029608440a487ad038a05c41fa80e106f62042047c87710f602361ec854705be0c3a02fc05500be02340698852811b015402f808d01a604b2046c04300aa0124028805f00b2299c58d823707b22a4c42b405f8bf2215202cc72b10ea21cc0ff843910ce0164428848f08221e9a02cc0d310e9015602f804900a2010c02a8095069a0164187830b01360c742b4808f0e1e1c2c2e1849f059607f4046409b81ea039a04ac0490086014402f8055012a07fc533824d0b86292204aca4714ba1e6c0ef82eb0706161405784010ffd015602a834d00b217e404a8a0680ab04f402a81ff026604c40f581d70442299c13f825d01fe026c0698a12813710e404d40ff81a6280a04dc6330c62054202fc05f00920144021809b03fe299c247824d01fe1044400409b80be012402880430822026c0c6c34d0616056e18d814f881e0b5a04dc7ff0bc6298202fc0430822017c02480510086026c07fc34d00b3299c11b81ff03d60844098814b061e0f3c02c8148813707fc069811f0eee1f7c50986d3142e04cc09881eb14ce06340c7814b044208441228149001e06d447e86a916362bf41a8834b07a213e202fc04900a217e450c8a1503b2287202ac5f9142901461cd80430092014402a805f013603fc43c85e3154e01dc3d440ff8872083c397409b90d6178c55380770f49017e43d88690bc61eac43b833908aa040c08380fe80ab17e4429872510aa10e442640518736014402f805480ef060c288405f83fe123c099818314ce09342e185110fe90156028839b0086012402a805f098e034c3bc843d15ca22ac18d836280bf0e6c028805f01a6281202fc04900860e6c028805501a60ce422a84d9020e0f3c07e837e80ab026c02a81ff02b6034c08f87dd00be01a40998347069604c45338183031a063c18a814f048a01dc53b8a950abd)))) (q (q (q (ReplayFast.packedGroup 6 0x2b8a01aca4714920d7445d402196460e441be84170a860934542802107a207b40ba853d042e084c17782f103f2061c2814021849a07b41268a8502ee05d409f80230042020c01a82c6826b04d400c4099816602620b3c24f0da209d209ac1990a55046e5168557145d026609a809908ba046c0938a2a823711740938153023629641268a7110d9054e0938a0c826b026409a812708ba017c5008a1f00be290c27a811b10c904d622e8099060e059c06981270236216c04e813506b604ea09aca95026a054c06740d381a627da0b3c09900be059c0bdc01708ba05ec0c7800d0ae6040a0c7c45d024e206c27a891e82f711740088643049a159a0b3c099002e11740b3812711f5059e00885fa82bb129c517411b823614da0a9c087053904b6076825f0a75047e1048a888133026407ac1af152a2c2204cc12d013203d451d8a3714660ab43f740f588ba026409680ff023e28ac006800701ea217a08fc38f023e157427b87f0823f28a4050800d10b903fe4fc80ff0ada1f6a04cc12d08ba047c04c815302c6298a0a9c15302ba201c3fc84f5001a1eaa0aec32102ba0c140068a5a82bb0c1443d815d14b60044494415394a6298427a855a813304b422e811f0132054c0b2c1631009054e096845d023e02640a9816182c2058c0068a5882c70934542814502ed05860b08163049a13d42ea41638642249c43c87150e220b342868227153a0c2c1cb839503ea07ec12081870aa905860b084f50a3905860088a5882a7297c528824d044e16ca04cc38f0132157427b87fb02a600343da87ad02bb08642694153871e13dc0a8c0110ff5026604c87f7029f200427a800d0f4d02661c782cd01320c8c19286570a8a0dfc2688489082e0ed40a78219150a15041f1414f8d060aca04cc099071e0b3419183250a8a0dfc2688489082e0ed400886f90565047e0a7811f02a21f845098a0d000e1de427f806906420b3400885ed06ea23fa0a8c1510aba136c3f24151871e285c3ef86d31416001c3bb82cd06460c942a2837f09a20ea420b82e7076a0044006843f05ca23f442883470a1a089c35481f503f609140dc8628829f287450c8a15055a1f8a096c05f08ba04b450f8007001a017c4fa80f510b104b622e805f025a16f40a7805f0b8a054412683ef00be16ea0a8c05f001a290a0a7c05f0b8104b602f812d149e281c27a8868825b1174096805f029e293451f850f0022244a0a7c05f029e09341f785da829f017c4358a43000e03d654e8183002203d2096c05f027a280c5028a0907b20c3c1a3829d013a04b423d4149824e29120a3c23701b5050626b816102ca00ca096c0cf02c6074a08dc09d03a2071c06784ea80d70cf4039405f80d602cc05a805e80fb09542a680bd0065017e22e805e80ab04b402a405f8236017c0a0807d000e16a448d823f145501f608d805f00fa1e4c51584510aa1050608d805f0022000c52b879307d628aa08dc05f00fa046c22e8a290263294c098823f123104c65148a5300060fac3c8411b80d6026c0968055098215fc5468477019610ac21a852d01be12e4557406b80d601f408d406b826204b404d805506ca01aa098c13d025a026c02a80510afe12cc0ee84328237117408d412d8676096208dc11b04a202745088a0d14162b8c1a3829d0b05046e04e809b0b060a9426184b908f212a4238407d818e2afc1cf83a106760694188806b898211da02fc01f0236073404d847b08f20d94035805f00f9046e096801f001a046c2ba845d131a143c470412d8012007a08dc01f001a046a08ec45d14b1046e22e89b081ef003400f40e381c60b4c16b83a105f9038e197832905fa0d5a069c12713f1006600c822f0302064c057c255006500b626e8a99008200b2054c12b02f5027e0478984813b059c2e44093825600e2047c00b0071007e00f8839003e00e4417845d003e023c00f883d07b220ec0498a6d1065024e00f8039105e0f5c00f83a51079023e15c8836803f023c00f8075935a049c2b0401f803e00e4047898100ea049c4c14075803e00e44c4898700ea136c4bf4075811e00e400f8981074a2622029c64b068203b402381a9099d007e0478075003e26bc4d883d900a629b44d0405380ea023c00f85a11361007e03a809f003e0be427b80af0152013c4c9401f80ea027c04980af00220f645718381068e001c1d484f7061a0b9413d832105ce237c3b08aeb00d2007c0a0809d00a502be4de89a90aba1f2a049c08f00ea024c1ec830715c60e041a3834f0692001c00884f7061a0e0c1d983f9020a038407680cb009a046c33e82b2812701fc03a809f060e26f44d4838f0152264c003801101260dfa054c9a901431624166409f893601d204dc33f07420b5a049c893019a0f3c255845b0a7603b40b8817915ba036203ac08f00ea265c093899880eb023c03a8093136e13d44c7409386e2049c27a89b080eb026c0478039013e26ac4da89a3000e0e3c3b2801111c60864532888d01ea013c0c181970f8a00f403a80690636143420781f10ac6024c1478aec813f049c047825a8137023c12889ab05ee0044471821908ce118c0a5848d0a72051a03cc25300f1025e12683ee811f00e422e8985130e025c4bf8565011d025e128808f8072023c22e898903b2260a047c03908c1021e1af846508ce0f241ac82970812) (ReplayFast.packedGroup 6 0xddc26741a78072137c07681ab03420a9c14c81cf09de29f20d0c2570085067e2918b2f0a99064e05580ed0ab2028c02d83f514f60aa4249415589ee272a0a5c44b08860fa4243413781da011c0f284ce81f303b429d8313085e0fa42258405080e100c02380ab004a185a06fc12701be00d2074c56d071e00d206fc0f3138e037c2ae89c081bf126c4e340dd898e00d2051c0250ab102160768299043e08b4115854c80ef08dc06e80df01c203e404281e9014500d64ea8035139201dc4c3842313e5021e09385a101e501de03b80f3006a27244ea89ef010627ca03bc035139227cc4ea824d0b1e05d403b87d6806b27bc05989f3130e275401a80f3010e016436186bf07b204dc4f280070ede0c3c1c0837f03260d3c1a483b30706004418288f507f2139421f84ed01d2141c24d89dc81d3250c4ea87d701d201e40c4889f0b96021209bc03501e6021c0ec8058810f00d4079800d13ca27bc00488f5075a151c4f94035810e00d43b740878a361f5c12889dd024e279417583d500b22bac164814b0636021c18a40f393a203cc4c189ed084602cc4e240f393d627b4107819d1389035e00680588087037402180d6819307b450f409394fe033c0aa813680b32124049883f108a01641c7804e80b3211402c84f71085024e049805984a20162063c0ed0a4615341e383a3088211341f280f30156121a02cc059107d024e421884510920f640498845108203ec18740938126126c4224093824e210a02cc059024e210202cc04f098e2112027c04f0042211c573818302b22ba406481a710aa05cc0da84e0809f21ec0278093033e21bc063805910ed024e43a887b0126207c0d081b68127024c0dbc08f108e049c1f9409381262154010816b108d024e43080930367108c00f40938126211c28780a0809f06a4423887b009e058c42a404f90ee21ec43481b310ea0f64283804f0f5506ce00c812710dd058e0b180a08353153c00cc86910ee1174423829f000a1cb401c8437101e02741b98ae710c209cc052882b003221ec2118854834300840078846833f00e41234199823e04b207ac0f50fcd05ae04780c98b2e07240648180806b05ac01a818115c2066201ac1cb096a068401a817e833311e414a816b0969065e2cc8b2c830f273455389dc82ab055406786e482d311c42098472816f001c16180ff00be02dc0bd82c10aa102de05b8007024e1e74003849b0f4102de00880ff029a05a405b8a3a82d30b0c07f8187000e113c0588168830f001c16180ff030e298c2c087a082d305a449485810e8d064e11d81f703d9061e467805f149905ee3c7805f0e7505a6441805f122d059647b88ef11e6049c47888f502d20594477416989b623b20b2c165024e23c20b2c8f7074a23ca0b0c011126e23ac05289c082a712644f44151913610744f241478a0e1fe2050c14702a605340508127004216c40b281510aa207c40b08a3510ba1fac2738a711466032c11b83450b5e22ca0b0c153028e02840a88ab5030616c40b2816f027a05a4280834302c211c20b4c0990fe10596093816f027a28c43f68ab5030614041a18471001a058625984b882a7028409380070f121e1404c85b682a30034050414f8e82017c3984147814203fe01080f68143028422e8147049203fa0a3c45d014228a407f8145945e04061ec8a6d145903fe22e8a2a81fb0e3c08040f58fde1fb421c871c814315e4050845d01ea0e6c51440f588ba28bc04c8a2a81b7008406540a18142036c2bc409995c60d1c04c40db88ba28ac06d80010f0209c421087e881b728a42d08a2e814300842ba40998b720c6c182408b8162113a01bc01111f100d60e1819e804302cc01a8127004100d6010803508ba283c0a980370aca280201bc251004100d601081270132117401a818f116100d601b82c3006a1174010817b0846296201bc03508ba00841288277092a290201ac45d004228b451582510726040c50f402181ea0082015c031035e0d04015864a80430264010845d006a00dc2e98a0b0a1a169201bc0990042117401b808b030e03f40d4856d0bb20dfa045c7e50fc21ebc09f87e2806f229c5078a0d027e284201ac9f7030e03fa010c09901b605a404c845d0142051c0a78021119613d40b240218132054401a803714ba2984010879a806f08041cc849714ca022c0a2803702e5054604c8187028f117452988c1040207b41268a54814302644598a33145228c40c38393001a2884050885c81b7036c16c8099032e064c0b0816302a2051c468855d117d051e0b1852f000e293c3c7800d0402107443581ed09e606ec0a3415181321ec4403820102a214343da41978132064c0cb8199116e22bc2ae88b48333065c0cc8a370b1a288a0c9c099030d036e22e81b301b602640b440db88ba02640c980db02c6290c52c811d882a15b206dc0db023906ce04c8a2f116228b409f8a2a835328142b687e081ff03fc4fa4165801a202a0b0c45d02ca058c53181611499066604c8197033228ec51383af0ad90666156813f1449065e3f687f10fde136c3f3419382c61fea06dc09902c6296c462820101b6143448f418f8846231206dc5a10f2e1fec52d841d0a26002443881bb154a036a0c3c2f70ae22bcc231417795160fa208ec163023905a60b4855315d22c1a09fc3d90839020e12683d90a0a)) (q (ReplayFast.packedGroup 6 0x277a015c02b114200044a289f1151a0112015c00d00ba00ac00f405d802223dc4eb89f103fa161c1d8402b801a00aa02dc00d000e1dc44eb89f100ca22841c8805d003e016c1bf83cf0cae190c4a2801100ee23da032c9f105b200044a28061814a006a02ec9d713e20b641c881fd0762006a02dc9cb00af0034059801e80a727044e68035016606744bf404b935a00844f14047946207f44634045824e03ca021c49913a50106059893d1386195c4e74039808200e44f140418502278a01cc56d02062782013c0f3000224f401389d90067109c01a402793c6029c0798027127a00040a883d913cd00b64f180a707562762013c0a7151a03ca012c1270aba03ca00dc01102c9005657c8464800702844e740018036000c2ac81b7004e00542a6802501460c4c158807b005a0a9c000402d802a000c2a680a30ab203b401281b700360c4c158807b0012177200ac003004e133c01981b7080e015c00d842f0626005401c40278006133c00a844b08860a0c019851f0666009c020831308ae00b42b5817080830a0c00a801b0073152c135820a804f0a0c0138033803614ec135812c804f0a0c00184cf0ab2006c1b784c900ba0fdc2bd4025800606dc26785590a461534141840d0146015c089810f00f60adc53d40038036000c152812d00060094217842b085a0c4c148847c8003000454b402581da009c225844d080a101c2018047004a03b430b80090c39009e0138003054a00e2016c2a7054a0054105819e804f005400182a701da0ce422a8047020e0094334854c8007006c0768027000600b40214003804e000c019804503b60102022c003002a009c04780ed008a078c02580b90466100c02983fb07460f0c235404b802a082c0224039803600e2022c033008302ac2a6403987d204b2019c01b062600b61368256804f0024000801b01da009c2ee8312804f00040768027015a02f2013c113004e09cc00d812d07d2019422a40278012000407681b1004e02b42d64027803603b4023805b04ae0c4a00ac01b01da005400080270a760364088810b0bb9009e016801500420f3c01984cf0636002c0134033806610bc1898237088600b400a80010042006c0768183001600240798617070605d40aa89c68067005400080ed0066112c20280090c2d00ce1f4802d802a03b401983e7005a0cb4039402d80660f94016805704120a0a019c01b033100b600a83e500ae2bfc00a8283040e0dbc016807100ba016c01983f7062500b60768045002a081c09181110536019a00ac0ed002a06bc0224015805a006c076803906ee0664203819f0412010400a80070022012a020c03900360664203804106ee00b428f83a30062100c05181e6802b00e41bb802d003603b40638209002a003c002804b83420aa403d40158072006c01680c7041204b41b7801500060d4c23d40158072010454c80148073006c2678137035604b401c807b089a111413383e88073006c26781ab025a00b407680070006001401281a1010a100c05d83a3078a04a424e8295012900b608f801b025a00b415f83e701c500b6016811f003603e412b82a902e203b40968177088a187418d83cf0042009c00781a6804f0c34079401b81da006c01c806100d60e84013831301b209541f4844500fa00e401380ed01b20f3c02f801b011e03cc25f80ed004e036400d803900d60e841f4842d085602bc0254027807201ac03080ed00da000c00780ab021e15340d283fd067a066c0ca81e30cd2011c013823308d501b6030801b01da03e412a80c3088a01b403eca73057605040f3406d80c2006c07c80c3086a10c4129806d011e0214057807d0416064c2a6407d80c2006c07c825301da0adc1fa8a8700f902be00d81b901f101ae01c84030a4608c403582a305a901ae201852304620c4c12982550b39018601c801b01da0004004806b01b2018428f83a10c2d01ae00d803901f2094c076806b0226016c0d28a7303110186030801b01da03641f4842b085a11fa030c01b01f205e429a4039815e1534201801b01da032401c80c104a60954030844b081a1014267813701b213f40198233017d018600d80af080600e407681a30ab22b5403083a30a3e036205ec05b008d00e605780ed0192100c1fd801b007202f2064c0af080600e400d80ed000202ec05ec14b074502ee2208405090d02be00d80bb014602f403c80af01f102ee0d180ba817f00e407680bf0c2d030629d8313080a177a05fc00d00b6011c167846a817715642678ad500ba0d4a056c44b081a185a01cc1a3000615642678ad500120d4a00dc0ed003600e429d80d9062e0c64149825306660cdc21a856b022e067c0f880cd07ea04340c18133003d00e601c80d50b9900e61f383e501da0aac01c800306c60afc09083bf0176067c056822b026a082a01cc31304aa0aac1f2801b017e05f40cd8195007200cc064801506c60afc092836f0182042420140c986260aac05f817d032a006c0cd801f0306149c03e40bf8626095411b82ab07ce006c07681790ab2133c0f0831b066604841a98033077e001c00280bf00fa07c41198115079a11740644115879a07b44e6401b81da00040048363037a0dbc08a8313003601740bc8044822b018c08a8180837b03640328318837305e423f410d815604342e8854c815f065405741b78ab2) (ReplayFast.packedGroup 6 0x1c01c8017060e01440108001001a032c0b1807310d500e6010805100fe058c07b817b04e21fd2016c9db140a008405084990291008e00b80510082008401680230bd60522011c12700ae01040288023148e001c51083eb0f15008e02b805100460f64513819d149d008e02b804100a200e41bf830f07020e0c0038011068e0ea408282e501c20b9c027804d029a154411a8022809b008403f814f0e3e013403e404f86fe0c341fc838107660c3c1a4841f0022001c028807f005e18ac316814f073a08fc2d3402f829a00ba01cc00d00ae0104028804f0072001c394403987d62162017c30f15d60e041a382b4805b010400b8021005a000400880070072012c065805b07b6138c55d8383068e0414070802f01a1016e01680010082008402580cb0072005c008805b146a0294491405b82ce155c519404b824e005a01cc017005a00e409380110002010401080cb14be012c490403980220034000804100420c1c24c80cb10be28e44858119005f08dc2e6402d802e0104010802d024e00bc3fe84990fd900be00b802d00ae00bc093803914b9012e2908a3080730104003879907d628c2017c12700ae010401084990642001c3c28a39029a04bc266818300f6032a016c01700ae01040938007005a00bc01c859b0f0500e61c782cd06022ad2017c0170082049c02b879b156a060c072816902da11c2016c017000e00340208057003a009c027856d07060c84283801107b20c2c1a3810501c200ec03487a2804f001c3908807156a0c04182401d8aba067426d87f0802f009c010845d005a005c4cb845d004226bc22e8051004226841c7801f003a1f0c2b680fd13550076010801f000224b4004846c802f009c22e8017003a283c0b18a5a803b009c22e80170b36025200bc02f0306009c016845d00a2005c50f8a2f145a155c03d8956802f009c22e80170b36296a00bc02f030600b4013801d002e016a00ec45d07b200742cf8039028d007622e80510b36290200bc02f0306009c22e805102fe08dc2fa802f030605f40da804b005a090c013845d002e15941c58085009e1bfc381814d0b2200e40fb81f30ff22bac03486a9058a0b6c01d801d08b2020202dc45d0261012e0178183004e1174028817f046e17d4081802c805f009c22e8051005e287c5538a40805f009c016845d005e28bc0808249145100be016802708ba00bc00b8565156a021201cc00114b6059c4b7402f805a009c22e8021026607fc097814303de294c52d8305049e0c8406580010ff100b6013845d009611745158051147e008422885c2804f01040178027138e274c016809f0be200d2016c041138e00e401681748073060c09d820902d1009e017804100a2009c036897f1382062c0c3402780a2009c06e8041139a028c4e0402f8082014403f8039005e27344e0805b0cae24ea017c027005e03744e9402f805e00e403f806d012700ac32b894080db0374013402f808226fc3e68041138e000401789368073009c02080510072271c06e89c08073009c028803900ab274c06e89cc807301fc01c802b013e250411480348073009c028802d01ba25fc5338034805b0934012402780721f4c016802713c500e6028803913b10146028808f0126026c02a81cf0afd014612880b500be03cc036805f00a202fc05e8024817f017c02089be817b014400180b500be02fa028c0b500a2017c01280bd084602fc4c040bd808202fc4e14051816a014402f80bd04a203043e980bf0049030602f825101e6126c05a40bd816a017c02080bd01be270c0128251017f023407940bd831605cc0da809b0afe015205ac05f016a027c02f809d02b6094427880cf01e613a414e40b580a2017c3ea804100fe02d401285e313a502ee1ed826509c62aec0268a6f063a0c7c1c2834f01d502e61d280b6816b22ac02f89c68167036c49b40af814224e2056c58b09522b9a055c2030049029e0ac82228147108c0124095800627da042c287123901f600080ca80f714b40b4406780821174514405d945a065c515404182d6010402e406389ee03ca02dc89900021f42020c04100b603cc01283d901f6016c0798ae30049010602d80f302de0104031806700a601b61d2802480d70384082406780b603cc0318065804a136c01a406380b603cc03180430081018e020812b00ad01064f1805b01e605bc01a80410fa615740298063063600941ec828c80c7016c07989e3060a0092020c9cf006a01040ce89808083278c02d80f3004a13dc1c9889b0002010202ec0b300b9016e059805b02d601764e98065013d016e0b5805a802b055c00a405b80c6016c02e406380b6273402d80b5112e065c01a405d824e03744e7405b816601941ea801e805f059c012402b8faa000444e4025804a00ac03689e68057009402d80f313e206340318058804b277c4f880250fb200ac02e4025805e009202dc06b00ce016c4ef4025806a131c012407781de0282039c5a3014101c627a80a0804b279c4f880250fb1018e006800913ce23dc1d68afd07060e041e782d705aa0c6c19882e701e61214582805905c20d1c038847b053a018c137407193e6275c0ce80b3131101b603380f3093627c2035c12713cd019e4f880b51142065c4f9403f807e03ca02dc05b006901960ce803480bb00d44f3805b898e27c2015c02b00b6))) (q (q (ReplayFast.packedGroup 6 0x23c00b800913fe13dc06940198256023c00489fa801f010400c801501e6003c04c8024803300644df4015824e0012007c01913a5001600b80038006023c01540038052008400189e302b204e451581f10029000e01480050036000a002c00502b204e40f8800f003600bc016400f801e056409c81f100520054483402f8f0202241c98a2c805300a400d89f6805b000400d88b0805700a400d80948053008c020802900be22c4516802b00ba28a2015c02b008200a402f88b1027e28ba014c0290057006c51540298052006c015806700360512015c51b005200ac01680230fd100b60118001005a0474033402d80460922015c023145500a600d8a1e8047010409e8008803700240118005001e04f4020801b002e00a43ba8a0d11f6283c05884468053002404780230036005c0538a5b04020052011c0130011006e00480130002002409e8041002e229c0c7808e8013005c00d8001003200841b480090b220062004c0170036006401080011116007c4d783350012238200dc019004203dc00c85770032006c011800100421264014838f11a2006400d80230042126400080070052004416181630056164414583ed098900ae0008480805300642c8801900460004010849909ee171a011c0ff024e001c2bb800100521cda00dc0190042005c000801b093201d40938007008e15443cc401b8032006c01181270042000445d80070f1616ac4d140238032008407b81270032001c00080b7001a008c038802b0e6e2c943bb402b800200a62a883eb05e5008e00c8021003e000401181fd000e049c010801f0aa21caa011c1271015006e00c80b9003203fc00d800700021e3c2d588be8037000407f83d90022006c28681ff03fa22f200dc87d083a245200cc0010032009400d805311320934586842312fd006e01280410052006c4e383910046018a00dc029004a006c09380f30a52108c02140298036011400080651139008e093801b8036005c000889b040200d200dc017004a010410189c28033005c02080191386000401a80291135006600c812701e6126c0a940198256009400c80250082021c4e34019801a06ca00bc45d0082002c00d80f3002e00644e3401788ba002c01a80170002008c44e8029840202aa011c45d001600d400d80f3002e025c012401b8016117402080010036271c44a847504a2270200dc45d001600d400b8001004a0934128801b092a227200dc00b0002117401a8017040608042638898802f005c128800b08ba03cc005845d13a600660468024802f002c22e8054802b023c0f582110159002e0478159000204e457480150419000600d80170032008c073801700460bac00d80010032002c062802d011e01441b9800f013a00a41048ae5063603d41658aef070600cc048840b062d008e00c802f0015005e00580170002023c01880230cae28aa011c0170016008c08d802a8047002c00080310496008a018c0010016005c09e804100a227dc5068a01014a0612011c643011d002e00580198002023c1b9809d03e20824560808f0046162a005c02d003600040478051003200ac3f3877f14462b9c007800b0306241442c8a27163600f40ec83cf06360c5c510402b802e014450f40198032000409e8041002e27dc515808f06e62b9c0f88183145a05d41c7837f02ba122a00cc02d00321fb426387ee8033000400d802b0072023c028802d001600dc0198ae7030600c451b878700320eb458d82eb05c208e401e40318036131c3c28001003600c4015808f013a00a417582cb0706024407882c9063606b201cc01b00a2243439f815f03bd00de01b87ed0bc21e1201bc06f098e06a2019ca31146610e43c1403192ba06443a7402f8002023c5738183027a010402889f51542289a016c001011e05640184029811e00a41dd84688057003c0004023839e012200dc0050001005e0098001802e006c01180010b6203fa000c0170036008407b802b0096006c01180a10042005c01680010b7d00b60b1800d0f5900ae025801b00460284010801703760f04065800100ee01c400887b48047005c093801b004200b40118017000e179c015802f00661ddc156877c8067008407b803307d62852019c55d0a0e0f6450e402f85b2034c15689fe8057008c00d8021002e179c01682d900fe00ac06986c90fb6000400680b3109602ec01b402b8046006c0108017000e00ac06580010f7e1c6c1f587e28057008c00b801b0042179c01680a50022059c481401b8046005c028801b138e037c3e689bf0002058200dc017024e00b4017801b031600fa00dc02d002e01fc015803313a61acc057800d00b2011416c80bb003500ce015802d005e04ac00b82d90096032c0308152805701fc00087cf002e049c015803901e500be00b8045007600bc019800101461f3a019c02d005e00ec01980a3127100ce019807f0126274a01dc017009a00ec06b404d802e012c00380f3005a03a43b6403b809603cc00b800700d200440168321002e0c2c2b68347070601ac01d402f81ee005a016c051005e2734028802f002e049c0798023005a014c01cc083004900be0288017004600bc2e78127149201c40068866805f008c028802f014227d2017c051002e008c0168007007228243b983d9005e00040b38948805f00844c587dd005e00344264039802e) (ReplayFast.packedGroup 3 0x4f400480410042005c001800d024e001c00f8783003a1e12012c0130082008400b800301ee010409e80090002009400b801d004a005c0018127116628cc22780b10b290076020813d001200040018029003a009c19085070d760f6445c4029860e010401080290722138c0658079034605a2014c8b907b20f2c1bf4025802e000c09380410032005c001813d0002002445a8a37079608140088003124202a44854019802e015c00140138032005c001801b002626fa00cc017000603fc00c812b011e005c004800313f627fc1d280d2803304ac04780190002002445140198256023c00c800913e9006600c83910256)) (q (ReplayFast.packedGroup 2 0x288a000c013008204f40048003000a2894513801514420f6420e8001115d00160028013008204f4004801700260104006805f000e1e140a688b5068a28da006c00d002602e4020400d8026010402f8127000e005c008800d14661e0c459808b1211005e00c8012800700940018012801b008c00940038082) (ReplayFast.packedGroup 0 0xd800301420002001c00b001d00060098041027a001400180010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17135 : (runProg 6 (evenMask 217) (s17135,get4 s17135 0) p17135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u122 := (R u123 (R u121 (R u113 Z2921 113) 121) 123)
  have u125 := (R u123 (R u121 (R u113 Z2930 113) 121) 123)
  have u105 := (R u123 (R u121 (R u113 Z2933 113) 121) 123)
  have u89 := (R u123 (R u121 (R u113 Z2934 113) 121) 123)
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
  have good : Claims4 f s17135 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z7015 u125 125),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1317,Z7643,Z1317,Z1317⟩,(R u48 Z2363 48),Z5305⟩,⟨⟨Z472,(R Z7185 u122 122),Z472,Z472⟩,(R u32 Z1574 32),(R (R Z2864 u54 54) u55 55),(R Z6250 u89 89)⟩,⟨⟨Z738,(R Z7340 u122 122),Z738,Z738⟩,Z1859,Z3618,(R Z6590 u122 122)⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z7492,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z4968,(R Z6830 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z7068,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1418 32),(R Z7689 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2407 48),Z5895⟩,⟨⟨Z531,(R Z7226 u125 125),Z531,Z531⟩,(R u32 Z1633 32),(R u123 (R u116 Z3087 116) 123),Z6361⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7370 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1931,Z3763,(R Z6728 u122 122)⟩,⟨⟨(R u118 Z1130 118),Z7522,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2180,Z5110,(R (R Z6868 u105 105) u125 125)⟩⟩,⟨⟨⟨Z289,Z7098,Z289,Z289⟩,⟨Z1477,(R Z7738 u122 122),Z1477,Z1477⟩,(R u112 Z2472 112),Z6042⟩,⟨⟨Z607,Z7257,Z607,Z607⟩,(R u96 Z1658 96),(R u123 (R u119 Z3254 119) 123),(R Z6438 u122 122)⟩,⟨⟨(R u51 Z943 51),(R Z7416 u105 105),(R u51 Z943 51),(R u51 Z943 51)⟩,(R u118 Z1969 118),Z3879,Z6769⟩,⟨⟨Z1175,Z7568,Z1175,Z1175⟩,(R u112 Z2275 112),Z5167,Z6949⟩⟩,⟨⟨⟨Z334,(R (R Z7125 u89 89) u122 122),Z334,Z334⟩,⟨(R u32 Z1523 32),(R (R Z7816 u122 122) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 Z2674 116),(R Z6166 u125 125)⟩,⟨⟨Z671,Z7311,Z671,Z671⟩,(R (R (R Z1787 u3 3) u33 33) u163 163),Z3433,(R Z6498 u89 89)⟩,⟨⟨Z1027,Z7444,Z1027,Z1027⟩,(R u119 Z2019 119),Z4838,Z6796⟩,⟨⟨(R u96 Z1235 96),Z7597,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2317,Z5253,(R Z6975 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z7042 u89 89),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1350,(R Z7651 u125 125),Z1350,Z1350⟩,(R u112 Z2377 112),(R Z5538 u120 120)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z7205,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,(R u32 Z1580 32),(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6290 u125 125)⟩,⟨⟨Z749,(R Z7345 u89 89),Z749,Z749⟩,Z1873,Z3677,(R Z6599 u125 125)⟩,⟨⟨Z1100,(R Z7500 u125 125),Z1100,Z1100⟩,Z2140,Z5057,(R (R Z6838 u89 89) u125 125)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z7074,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1432 32),(R Z7697 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2428 112),Z5980⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z7230,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,(R u96 Z1645 96),Z3121,Z6368⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7396 u122 122) u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1951,Z3826,Z6738⟩,⟨⟨(R u118 Z1137 118),(R Z7530 u125 125),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2189,Z5122,(R Z6894 u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7106 u125 125),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1482,(R Z7747 u125 125),Z1482,Z1482⟩,(R u112 Z2476 112),Z6066⟩,⟨⟨Z622,(R Z7269 u122 122),Z622,Z622⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R u48 (R u32 Z3283 32) 48),(R Z6451 u89 89)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7424,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1981,Z3886,Z6779⟩,⟨⟨(R u119 Z1187 119),(R Z7575 u122 122),(R u119 Z1187 119),(R u119 Z1187 119)⟩,(R u112 Z2285 112),Z5184,(R Z6956 u122 122)⟩⟩,⟨⟨⟨Z354,(R Z7134 u122 122),Z354,Z354⟩,(R u32 Z1535 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6184⟩,⟨⟨Z695,(R Z7319 u125 125),Z695,Z695⟩,Z1819,Z3452,(R (R Z6507 u89 89) u105 105)⟩,⟨⟨(R u116 Z1031 116),(R Z7452 u125 125),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2035 48),Z4857,(R Z6803 u122 122)⟩,⟨⟨Z1255,(R Z7605 u105 105),Z1255,Z1255⟩,(R (R Z2342 u105 105) u125 125),Z5263,(R Z6983 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z7052 u125 125),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1360,(R Z7659 u125 125),Z1360,Z1360⟩,(R u112 Z2387 112),Z5633⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7212 u122 122),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u96 Z1600 96),(R u123 (R u121 Z3029 121) 123),(R Z6306 u89 89)⟩,⟨⟨Z764,Z7353,Z764,Z764⟩,Z1899,Z3716,(R (R Z6649 u105 105) u125 125)⟩,⟨⟨(R Z1119 u54 54),(R Z7505 u105 105),(R Z1119 u54 54),(R Z1119 u54 54)⟩,Z2145,Z5067,Z6848⟩⟩,⟨⟨⟨Z261,(R Z7084 u89 89),Z261,Z261⟩,⟨(R u96 Z1451 96),(R (R Z7705 u89 89) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2434 112),Z5997⟩,⟨⟨Z567,(R Z7239 u89 89),Z567,Z567⟩,(R u96 Z1649 96),(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6406 u89 89)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z7404 u105 105),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R u118 Z1956 118),Z3831,Z6748⟩,⟨⟨(R u118 Z1141 118),(R Z7538 u125 125),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z2237 u105 105),Z5141,(R Z6916 u125 125)⟩⟩,⟨⟨⟨Z309,Z7110,Z309,Z309⟩,⟨Z1486,(R Z7769 u105 105),Z1486,Z1486⟩,(R u112 Z2480 112),(R Z6098 u125 125)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R (R Z7291 u122 122) u125 125),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,(R (R Z1759 u97 97) u114 114),(R u112 (R u96 Z3309 96) 112),Z6460⟩,⟨⟨(R Z1014 u52 52),(R Z7431 u122 122),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1995,Z4755,Z6783⟩,⟨⟨(R u119 Z1194 119),(R Z7580 u89 89),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2301,Z5203,Z6961⟩⟩,⟨⟨⟨Z382,(R Z7144 u125 125),Z382,Z382⟩,(R u96 Z1549 96),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z6194⟩,⟨⟨Z704,Z7324,Z704,Z704⟩,Z1833,Z3465,Z6538⟩,⟨⟨Z1044,(R Z7460 u125 125),Z1044,Z1044⟩,(R u112 Z2061 112),Z4908,(R Z6817 u125 125)⟩,⟨⟨Z1307,(R (R Z7617 u105 105) u125 125),Z1307,Z1307⟩,(R u48 Z2349 48),Z5267,(R (R Z6991 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7057 u89 89),Z158,Z158⟩,⟨Z1374,(R (R Z7670 u105 105) u122 122),Z1374,Z1374⟩,(R u48 Z2403 48),(R Z5743 u120 120)⟩,⟨⟨Z512,Z7217,Z512,Z512⟩,(R u96 Z1604 96),(R u123 (R u121 Z3037 121) 123),(R Z6322 u105 105)⟩,⟨⟨Z777,Z7362,Z777,Z777⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3759,(R (R Z6707 u122 122) u125 125)⟩,⟨⟨Z1126,(R Z7514 u89 89),Z1126,Z1126⟩,Z2156,Z5071,(R Z6856 u105 105)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z7088 u105 105),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1472,(R (R (R Z7717 u89 89) u105 105) u125 125),Z1472,Z1472⟩,(R u48 Z2456 48),(R Z6018 u122 122)⟩,⟨⟨Z594,(R (R Z7247 u89 89) u125 125),Z594,Z594⟩,(R u96 Z1653 96),(R (R Z3207 u122 122) u125 125),Z6412⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7412 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u118 Z1960 118),Z3874,(R Z6761 u122 122)⟩,⟨⟨Z1154,(R (R Z7549 u105 105) u122 122),Z1154,Z1154⟩,(R u48 Z2255 48),Z5146,Z6936⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z7118 u89 89),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R Z7781 u105 105) u125 125),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u112 Z2484 112),Z6122⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7299,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1765,Z3395,(R Z6482 u122 122)⟩,⟨⟨(R u116 Z1019 116),(R Z7436 u89 89),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u119 Z2009 119),Z4778,(R Z6790 u122 122)⟩,⟨⟨(R u32 Z1218 32),Z7588,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2312,Z5230,(R Z6970 u125 125)⟩⟩,⟨⟨⟨Z403,(R (R Z7157 u105 105) u125 125),Z403,Z403⟩,(R u96 Z1559 96),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R Z6230 u125 125)⟩,⟨⟨Z724,(R Z7332 u89 89),Z724,Z724⟩,(R u116 Z1852 116),Z3540,Z6569⟩,⟨⟨Z1070,(R (R Z7471 u105 105) u122 122),Z1070,Z1070⟩,(R u112 Z2074 112),Z4924,(R Z6822 u105 105)⟩,⟨⟨Z1313,(R Z7635 u89 89),Z1313,Z1313⟩,(R u48 Z2359 48),Z5287,(R Z7006 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z7019 u105 105) u122 122),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1324,Z7644,Z1324,Z1324⟩,(R u48 Z2364 48),Z5306⟩,⟨⟨Z475,(R Z7187 u125 125),Z475,Z475⟩,(R u32 Z1575 32),(R (R Z2865 u52 52) u55 55),Z6261⟩,⟨⟨Z739,(R Z7342 u125 125),Z739,Z739⟩,(R u116 Z1860 116),Z3619,(R Z6591 u122 122)⟩,⟨⟨Z1095,Z7493,Z1095,Z1095⟩,Z2136,Z4986,(R Z6831 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z7070,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1419 32),(R (R Z7690 u89 89) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2408 48),Z5970⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z7227 u89 89),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,(R u32 Z1642 32),Z3108,Z6363⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7376 u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1937,Z3764,Z6734⟩,⟨⟨(R u118 Z1131 118),Z7523,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R (R Z2183 u105 105) u122 122),Z5116,(R (R Z6882 u122 122) u125 125)⟩⟩,⟨⟨⟨Z293,Z7099,Z293,Z293⟩,⟨Z1478,(R Z7740 u125 125),Z1478,Z1478⟩,(R u112 Z2473 112),Z6052⟩,⟨⟨Z616,(R Z7262 u122 122),Z616,Z616⟩,Z1712,(R u123 (R u119 Z3255 119) 123),(R Z6439 u122 122)⟩,⟨⟨(R u51 Z945 51),(R Z7420 u122 122),(R u51 Z945 51),(R u51 Z945 51)⟩,(R u118 Z1970 118),Z3880,(R Z6772 u105 105)⟩,⟨⟨(R u119 Z1178 119),Z7569,(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u112 Z2279 112),Z5173,Z6950⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R Z7127 u89 89) u125 125),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1530 32),(R (R (R Z7831 u105 105) u122 122) u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z6170⟩,⟨⟨Z676,Z7312,Z676,Z676⟩,Z1796,Z3434,(R Z6499 u89 89)⟩,⟨⟨(R u116 Z1028 116),Z7445,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u119 Z2020 119),Z4842,Z6797⟩,⟨⟨(R u96 Z1238 96),(R Z7598 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2319,Z5258,(R Z6979 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z7045,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1355 u89 89) u122 122),Z7652,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,(R u112 Z2378 112),Z5539⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z7206,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,(R u32 Z1581 32),(R (R (R Z2971 u50 50) u57 57) u186 186),Z6294⟩,⟨⟨Z761,(R (R Z7346 u89 89) u105 105),Z761,Z761⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3684,(R (R Z6641 u105 105) u122 122)⟩,⟨⟨Z1101,Z7502,Z1101,Z1101⟩,Z2141,Z5058,Z6840⟩⟩,⟨⟨⟨Z186,(R Z7079 u122 122),Z186,Z186⟩,⟨(R u96 Z1440 96),(R (R Z7698 u89 89) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2429 112),Z5989⟩,⟨⟨(R u67 Z543 67),(R Z7231 u105 105),(R u67 Z543 67),(R u67 Z543 67)⟩,(R u96 Z1646 96),(R (R (R Z3126 u53 53) u57 57) u189 189),Z6401⟩,⟨⟨Z883,Z7401,Z883,Z883⟩,(R u118 Z1953 118),Z3827,Z6740⟩,⟨⟨Z1138,Z7531,Z1138,Z1138⟩,Z2202,Z5127,(R Z6898 u122 122)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7107 u89 89),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1483,(R (R Z7751 u105 105) u122 122),Z1483,Z1483⟩,(R u112 Z2477 112),Z6068⟩,⟨⟨Z628,(R Z7271 u125 125),Z628,Z628⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R u48 (R u32 Z3284 32) 48),Z6454⟩,⟨⟨Z989,Z7425,Z989,Z989⟩,Z1984,Z4734,Z6780⟩,⟨⟨(R u119 Z1189 119),(R Z7577 u125 125),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u112 Z2286 112),Z5185,(R Z6958 u125 125)⟩⟩,⟨⟨⟨Z377,(R Z7136 u125 125),Z377,Z377⟩,(R u96 Z1546 96),(R (R u116 (R Z2679 u115 115) 116) u120 120),Z6186⟩,⟨⟨Z697,Z7320,Z697,Z697⟩,Z1822,Z3456,(R (R Z6530 u89 89) u125 125)⟩,⟨⟨(R u116 Z1035 116),Z7453,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u48 Z2048 48),Z4858,(R Z6805 u125 125)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7609 u122 122),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R Z2343 u105 105),(R Z5264 u120 120),(R Z6984 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z7053,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1362,(R Z7660 u105 105),Z1362,Z1362⟩,(R u112 Z2388 112),Z5658⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z7214 u125 125),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u96 Z1601 96),(R u123 Z3031 123),Z6310⟩,⟨⟨Z765,(R Z7355 u105 105),Z765,Z765⟩,(R (R Z1919 u69 69) u97 97),Z3735,(R (R Z6650 u105 105) u125 125)⟩,⟨⟨Z1122,(R Z7511 u125 125),Z1122,Z1122⟩,Z2146,Z5068,(R Z6849 u105 105)⟩⟩,⟨⟨⟨Z262,Z7085,Z262,Z262⟩,⟨(R u96 Z1452 96),(R (R Z7709 u89 89) u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2435 112),Z5999⟩,⟨⟨Z586,(R Z7240 u89 89),Z586,Z586⟩,(R u96 Z1650 96),Z3165,(R Z6407 u89 89)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z7408 u122 122),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,Z1957,Z3832,Z6750⟩,⟨⟨Z1142,(R Z7539 u105 105),Z1142,Z1142⟩,(R u48 Z2243 48),Z5143,(R Z6929 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R Z7111 u105 105),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1500,(R Z7773 u122 122),Z1500,Z1500⟩,(R u112 Z2481 112),Z6110⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z7296 u89 89),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3335,Z6463⟩,⟨⟨(R Z1015 u52 52),(R Z7433 u125 125),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z1999,Z4757,Z6784⟩,⟨⟨Z1195,(R (R Z7581 u89 89) u105 105),Z1195,Z1195⟩,Z2307,Z5211,Z6962⟩⟩,⟨⟨⟨Z383,(R Z7145 u105 105),Z383,Z383⟩,(R u96 Z1556 96),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z6198⟩,⟨⟨Z706,(R Z7325 u105 105),Z706,Z706⟩,(R Z1844 u52 52),Z3510,(R Z6542 u105 105)⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z7461 u105 105),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,(R u112 Z2065 112),Z4910,Z6819⟩,⟨⟨Z1309,(R (R Z7631 u122 122) u125 125),Z1309,Z1309⟩,(R u48 Z2350 48),Z5272,(R Z6998 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z159,Z7059,Z159,Z159⟩,⟨(R u123 Z1395 123),(R (R Z7672 u105 105) u125 125),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u48 Z2404 48),Z5744⟩,⟨⟨Z518,Z7218,Z518,Z518⟩,(R u96 Z1606 96),(R u123 (R u121 Z3038 121) 123),(R Z6324 u105 105)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7363 u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1924,Z3760,Z6719⟩,⟨⟨Z1127,(R (R Z7515 u89 89) u105 105),Z1127,Z1127⟩,Z2159,Z5072,(R Z6860 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z7092 u122 122),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1473,(R (R (R Z7731 u89 89) u122 122) u125 125),Z1473,Z1473⟩,(R u48 Z2457 48),(R Z6019 u122 122)⟩,⟨⟨Z595,Z7249,Z595,Z595⟩,(R u96 Z1654 96),Z3211,Z6416⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z7413,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u118 Z1962 118),Z3875,(R Z6763 u125 125)⟩,⟨⟨Z1160,(R (R Z7551 u105 105) u125 125),Z1160,Z1160⟩,(R u48 Z2260 48),Z5147,Z6937⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z7119 u89 89),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1520 32),(R (R Z7795 u122 122) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2487 112),(R Z6126 u89 89)⟩,⟨⟨(R Z668 u69 69),(R Z7304 u122 122),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1770,Z3397,(R Z6490 u125 125)⟩,⟨⟨(R u116 Z1022 116),(R (R Z7437 u89 89) u105 105),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2014,Z4779,(R Z6792 u125 125)⟩,⟨⟨(R u32 Z1221 32),(R Z7590 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2313,Z5240,(R Z6971 u89 89)⟩⟩,⟨⟨⟨Z404,(R (R Z7171 u122 122) u125 125),Z404,Z404⟩,(R u96 Z1560 96),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z6234⟩,⟨⟨Z735,Z7334,Z735,Z735⟩,(R u116 Z1856 116),Z3614,Z6571⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R Z7473 u105 105) u125 125),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z2084,Z4926,(R Z6826 u122 122)⟩,⟨⟨Z1314,(R (R Z7636 u89 89) u105 105),Z1314,Z1314⟩,(R u48 Z2360 48),Z5298,(R Z7008 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z7021 u105 105) u125 125),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1327,(R Z7645 u105 105),Z1327,Z1327⟩,(R u112 Z2375 112),Z5368⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z7191 u89 89),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,(R u32 Z1576 32),(R (R Z2866 u52 52) u54 54),(R Z6266 u105 105)⟩,⟨⟨Z740,(R Z7343 u89 89),Z740,Z740⟩,Z1866,Z3620,(R Z6592 u122 122)⟩,⟨⟨Z1096,(R Z7494 u105 105),Z1096,Z1096⟩,Z2138,Z5007,(R (R Z6832 u89 89) u105 105)⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z7071 u89 89),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u32 Z1424 32),(R (R Z7694 u89 89) u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2409 48),Z5974⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z7228,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,(R u96 Z1643 96),Z3109,Z6365⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7380 u105 105) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1942,Z3784,Z6736⟩,⟨⟨Z1133,(R Z7524 u105 105),Z1133,Z1133⟩,(R (R Z2185 u105 105) u122 122),Z5117,Z6891⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7100 u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1479,(R Z7741 u105 105),Z1479,Z1479⟩,(R u112 Z2474 112),Z6054⟩,⟨⟨Z618,(R Z7264 u125 125),Z618,Z618⟩,Z1723,(R u48 (R u32 Z3274 32) 48),(R Z6449 u89 89)⟩,⟨⟨(R u51 Z954 51),(R Z7422 u125 125),(R u51 Z954 51),(R u51 Z954 51)⟩,Z1972,Z3881,(R Z6776 u122 122)⟩,⟨⟨(R u119 Z1181 119),Z7570,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u112 Z2280 112),Z5178,Z6951⟩⟩,⟨⟨⟨(R u67 Z344 67),Z7128,(R u67 Z344 67),(R u67 Z344 67)⟩,(R u32 Z1531 32),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z6174⟩,⟨⟨Z679,(R Z7313 u105 105),Z679,Z679⟩,(R (R Z1812 u97 97) u115 115),Z3437,(R Z6500 u89 89)⟩,⟨⟨Z1029,(R Z7446 u105 105),Z1029,Z1029⟩,(R u119 Z2023 119),Z4853,Z6798⟩,⟨⟨(R u96 Z1241 96),(R Z7602 u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2330,Z5259,(R Z6981 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z7046 u105 105),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z7653 u105 105),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,(R u112 Z2385 112),Z5601⟩,⟨⟨Z501,Z7207,Z501,Z501⟩,(R u32 Z1582 32),(R u123 (R u121 Z3026 121) 123),Z6298⟩,⟨⟨Z762,(R (R Z7350 u89 89) u122 122),Z762,Z762⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3708,(R (R Z6642 u105 105) u122 122)⟩,⟨⟨Z1107,Z7503,Z1107,Z1107⟩,Z2143,Z5062,(R Z6845 u122 122)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z7081 u125 125),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z7702 u89 89) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2430 112),Z5991⟩,⟨⟨(R Z561 u73 73),(R Z7235 u122 122),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u96 Z1647 96),(R (R (R Z3127 u53 53) u57 57) u189 189),Z6402⟩,⟨⟨Z894,Z7402,Z894,Z894⟩,Z1954,Z3829,(R Z6745 u122 122)⟩,⟨⟨(R u118 Z1139 118),(R Z7532 u105 105),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2204,Z5133,(R Z6900 u125 125)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7108,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1484,(R (R Z7753 u105 105) u125 125),Z1484,Z1484⟩,(R u112 Z2478 112),(R Z6074 u105 105)⟩,⟨⟨Z634,(R (R Z7275 u105 105) u122 122),Z634,Z634⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R u112 (R u96 Z3300 96) 112),Z6457⟩,⟨⟨Z992,Z7426,Z992,Z992⟩,Z1990,Z4745,Z6781⟩,⟨⟨(R u119 Z1190 119),(R Z7578 u89 89),(R u119 Z1190 119),(R u119 Z1190 119)⟩,Z2292,Z5186,Z6959⟩⟩,⟨⟨⟨Z378,(R Z7138 u105 105),Z378,Z378⟩,(R u96 Z1547 96),(R u118 Z2780 118),Z6188⟩,⟨⟨Z702,Z7322,Z702,Z702⟩,Z1825,Z3458,Z6534⟩,⟨⟨Z1036,(R Z7454 u105 105),Z1036,Z1036⟩,(R u48 Z2050 48),Z4903,(R Z6811 u105 105)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7611 u125 125),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R (R Z2344 u105 105) u125 125),Z5265,(R (R Z6985 u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z7054,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1363,(R Z7664 u122 122),Z1363,Z1363⟩,(R u112 Z2389 112),Z5712⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z7215,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u96 Z1602 96),(R u123 Z3032 123),Z6314⟩,⟨⟨Z773,(R Z7359 u122 122),Z773,Z773⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3741,(R (R Z6651 u105 105) u125 125)⟩,⟨⟨Z1124,(R Z7512 u89 89),Z1124,Z1124⟩,Z2150,(R Z5069 u120 120),(R Z6853 u122 122)⟩⟩,⟨⟨⟨Z263,Z7086,Z263,Z263⟩,⟨(R u96 Z1456 96),(R (R Z7711 u89 89) u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2436 112),(R Z6002 u105 105)⟩,⟨⟨Z588,(R (R Z7241 u89 89) u105 105),Z588,Z588⟩,(R u96 Z1651 96),(R Z3182 u54 54),(R Z6408 u89 89)⟩,⟨⟨Z920,(R Z7410 u125 125),Z920,Z920⟩,(R u118 Z1958 118),Z3861,(R Z6753 u89 89)⟩,⟨⟨Z1148,(R Z7543 u122 122),Z1148,Z1148⟩,(R u48 Z2247 48),(R Z5144 u120 120),(R Z6931 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z7115 u122 122),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1506,(R Z7775 u125 125),Z1506,Z1506⟩,(R u112 Z2482 112),Z6118⟩,⟨⟨Z660,Z7297,Z660,Z660⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3337,(R Z6465 u105 105)⟩,⟨⟨Z1016,(R Z7434 u89 89),Z1016,Z1016⟩,Z2004,Z4763,Z6785⟩,⟨⟨(R u32 Z1203 32),(R (R Z7585 u89 89) u122 122),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2308,Z5217,(R Z6964 u105 105)⟩⟩,⟨⟨⟨Z400,(R Z7149 u122 122),Z400,Z400⟩,(R u96 Z1557 96),(R u119 Z2833 119),(R Z6206 u105 105)⟩,⟨⟨Z714,(R Z7329 u122 122),Z714,Z714⟩,Z1846,Z3515,(R Z6558 u122 122)⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z7465 u122 122),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,(R u112 Z2067 112),Z4915,Z6820⟩,⟨⟨Z1311,(R Z7633 u89 89),Z1311,Z1311⟩,(R u48 Z2351 48),Z5279,(R Z7000 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R Z7061 u105 105),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u123 Z1404 123),(R (R Z7686 u122 122) u125 125),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u48 Z2405 48),Z5745⟩,⟨⟨Z519,(R Z7220 u105 105),Z519,Z519⟩,(R u96 Z1607 96),(R u123 (R Z3050 u115 115) 123),(R Z6338 u122 122)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7367 u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1925,Z3761,(R Z6720 u89 89)⟩,⟨⟨(R u118 Z1128 118),(R (R Z7519 u89 89) u122 122),(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z2162,Z5077,(R Z6862 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z7094 u125 125),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1475,Z7733,Z1475,Z1475⟩,(R u48 Z2458 48),Z6030⟩,⟨⟨Z605,(R Z7254 u122 122),Z605,Z605⟩,(R u96 Z1655 96),(R Z3235 u55 55),(R Z6422 u105 105)⟩,⟨⟨Z936,Z7414,Z936,Z936⟩,Z1963,Z3877,Z6767⟩,⟨⟨Z1162,(R (R Z7565 u122 122) u125 125),Z1162,Z1162⟩,(R u48 Z2261 48),Z5152,(R Z6939 u105 105)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z7120 u89 89),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1521 32),(R (R Z7800 u105 105) u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u51 (R u49 Z2591 49) 51),Z6130⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7306 u125 125),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u51 Z1773 51),Z3399,(R Z6494 u89 89)⟩,⟨⟨(R u116 Z1024 116),(R (R Z7441 u89 89) u122 122),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u119 Z2015 119),Z4833,Z6794⟩,⟨⟨(R u96 Z1229 96),(R Z7594 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2314,Z5242,Z6972⟩⟩,⟨⟨⟨Z405,Z7178,Z405,Z405⟩,(R u96 Z1561 96),(R (R u119 (R Z2838 u115 115) 119) u120 120),Z6239⟩,⟨⟨Z736,Z7335,Z736,Z736⟩,Z1857,Z3616,(R Z6574 u105 105)⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z7487 u122 122) u125 125),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z4928,(R Z6828 u125 125)⟩,⟨⟨Z1315,(R (R Z7640 u89 89) u122 122),Z1315,Z1315⟩,(R u48 Z2361 48),(R Z5303 u120 120),(R Z7009 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z7035 u122 122) u125 125),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1347,(R Z7649 u122 122),Z1347,Z1347⟩,(R u112 Z2376 112),Z5459⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z7202,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,(R u32 Z1578 32),Z2965,(R Z6282 u122 122)⟩,⟨⟨Z747,(R Z7344 u89 89),Z747,Z747⟩,Z1871,Z3658,(R Z6597 u125 125)⟩,⟨⟨Z1098,(R Z7498 u122 122),Z1098,Z1098⟩,Z2139,Z5023,(R (R Z6836 u89 89) u122 122)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z7072,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1430 32),(R (R Z7696 u89 89) u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2411 48),Z5978⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z7229,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,(R u96 Z1644 96),Z3115,Z6367⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7382 u105 105) u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z1948 u54 54),Z3787,(R Z6737 u89 89)⟩,⟨⟨(R u118 Z1134 118),(R Z7528 u122 122),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2188 u122 122),Z5120,Z6893⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7104 u122 122),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1480,(R Z7745 u122 122),Z1480,Z1480⟩,(R u112 Z2475 112),Z6062⟩,⟨⟨Z621,(R Z7265 u105 105),Z621,Z621⟩,(R (R (R Z1734 u2 2) u33 33) u162 162),(R u48 (R u32 Z3280 32) 48),(R Z6450 u89 89)⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z7423 u89 89),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,Z1977,Z3884,(R Z6778 u125 125)⟩,⟨⟨(R u119 Z1184 119),(R Z7571 u105 105),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u112 Z2281 112),(R Z5183 u120 120),(R Z6952 u105 105)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z7129,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1533 32),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z6182⟩,⟨⟨Z694,(R Z7317 u122 122),Z694,Z694⟩,Z1818,Z3439,(R (R Z6506 u89 89) u105 105)⟩,⟨⟨(R u116 Z1030 116),(R Z7450 u122 122),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2025,Z4854,(R Z6799 u105 105)⟩,⟨⟨(R u96 Z1244 96),(R Z7604 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2336,Z5262,(R Z6982 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z7050 u122 122),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1359 u122 122),(R Z7657 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,(R u112 Z2386 112),Z5603⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z7208 u105 105),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 Z1599 96),(R u123 (R u121 Z3028 121) 123),Z6302⟩,⟨⟨Z763,(R (R Z7352 u89 89) u125 125),Z763,Z763⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3710,(R (R Z6643 u105 105) u122 122)⟩,⟨⟨Z1112,Z7504,Z1112,Z1112⟩,Z2144,Z5063,(R Z6847 u125 125)⟩⟩,⟨⟨⟨Z247,Z7082,Z247,Z247⟩,⟨(R u96 Z1450 96),(R (R Z7704 u89 89) u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2431 112),Z5996⟩,⟨⟨Z565,(R Z7238 u89 89),Z565,Z565⟩,(R u96 Z1648 96),(R (R (R Z3130 u53 53) u57 57) u189 189),Z6404⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z7403,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,Z1955,Z3830,(R Z6747 u125 125)⟩,⟨⟨(R u118 Z1140 118),(R Z7536 u122 122),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2214 u59 59),Z5138,Z6905⟩⟩,⟨⟨⟨Z308,Z7109,Z308,Z308⟩,⟨Z1485,(R (R Z7767 u122 122) u125 125),Z1485,Z1485⟩,(R u112 Z2479 112),(R Z6090 u122 122)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R (R Z7277 u105 105) u125 125),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,Z1749,(R u112 (R u96 Z3306 96) 112),Z6459⟩,⟨⟨Z1003,(R Z7427 u105 105),Z1003,Z1003⟩,Z1992,Z4751,(R Z6782 u89 89)⟩,⟨⟨(R u119 Z1192 119),(R Z7579 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2295,Z5197,(R Z6960 u89 89)⟩⟩,⟨⟨⟨Z379,(R Z7142 u122 122),Z379,Z379⟩,(R u96 Z1548 96),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R Z6190 u89 89)⟩,⟨⟨Z703,Z7323,Z703,Z703⟩,Z1831,Z3460,Z6536⟩,⟨⟨Z1042,(R Z7458 u122 122),Z1042,Z1042⟩,(R u112 Z2058 112),Z4904,(R Z6815 u122 122)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7615 u105 105) u122 122),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R Z2345 u125 125),Z5266,(R (R Z6989 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,Z7056,Z141,Z141⟩,⟨Z1371,(R Z7666 u125 125),Z1371,Z1371⟩,(R u48 Z2402 48),Z5720⟩,⟨⟨(R Z511 u66 66),(R Z7216 u89 89),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u96 Z1603 96),(R u123 Z3035 123),Z6318⟩,⟨⟨Z775,(R Z7361 u125 125),Z775,Z775⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3758,(R (R Z6705 u122 122) u125 125)⟩,⟨⟨(R u118 Z1125 118),(R Z7513 u89 89),(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2153,Z5070,(R Z6855 u125 125)⟩⟩,⟨⟨⟨Z267,Z7087,Z267,Z267⟩,⟨Z1466,(R (R (R Z7715 u89 89) u105 105) u122 122),Z1466,Z1466⟩,(R u112 Z2437 112),(R Z6017 u122 122)⟩,⟨⟨Z591,(R (R Z7245 u89 89) u122 122),Z591,Z591⟩,(R u96 Z1652 96),(R Z3184 u54 54),Z6410⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7411,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1959,Z3873,Z6756⟩,⟨⟨Z1151,(R Z7545 u125 125),Z1151,Z1151⟩,(R u48 Z2249 48),Z5145,(R Z6935 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z7117 u125 125),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1514 u89 89) u125 125),(R (R Z7779 u105 105) u122 122),(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,(R u112 Z2483 112),Z6120⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7298,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3339,(R Z6466 u105 105)⟩,⟨⟨Z1017,(R Z7435 u89 89),Z1017,Z1017⟩,(R u119 Z2006 119),Z4773,(R Z6786 u105 105)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7587 u89 89) u125 125),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2311,Z5224,(R Z6968 u122 122)⟩⟩,⟨⟨⟨Z401,(R (R Z7155 u105 105) u122 122),Z401,Z401⟩,(R u96 Z1558 96),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R Z6222 u122 122)⟩,⟨⟨Z721,(R Z7331 u125 125),Z721,Z721⟩,(R u116 Z1847 116),Z3528,(R Z6566 u125 125)⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z7467 u125 125),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,(R u112 Z2071 112),Z4916,Z6821⟩,⟨⟨Z1312,(R Z7634 u89 89),Z1312,Z1312⟩,(R u48 Z2352 48),Z5280,Z7001⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R Z7065 u122 122),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z1407 u89 89),(R Z7688 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2406 48),Z5746⟩,⟨⟨Z522,(R Z7224 u122 122),Z522,Z522⟩,(R u96 Z1608 96),(R u123 (R u116 Z3086 116) 123),(R Z6346 u125 125)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7369 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1929,Z3762,Z6721⟩,⟨⟨Z1129,(R (R Z7521 u89 89) u125 125),Z1129,Z1129⟩,Z2177,Z5104,(R (R Z6866 u105 105) u122 122)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z7097,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1476,(R Z7734 u105 105),Z1476,Z1476⟩,(R u48 Z2471 48),Z6034⟩,⟨⟨Z606,(R Z7256 u125 125),Z606,Z606⟩,(R u96 Z1656 96),(R (R Z3236 u55 55) u59 59),(R Z6437 u122 122)⟩,⟨⟨Z941,Z7415,Z941,Z941⟩,(R u118 Z1967 118),Z3878,(R Z6768 u89 89)⟩,⟨⟨(R Z1173 u55 55),(R Z7567 u89 89),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2269 112),Z5160,Z6947⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R Z7121 u89 89) u105 105),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1522 32),(R (R Z7802 u105 105) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z6136⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z7310,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u51 Z1782 51),Z3432,(R Z6497 u89 89)⟩,⟨⟨(R u116 Z1025 116),(R (R Z7443 u89 89) u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u119 Z2017 119),(R Z4834 u120 120),(R Z6795 u89 89)⟩,⟨⟨(R u96 Z1232 96),(R Z7596 u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2315,Z5247,Z6974⟩⟩,⟨⟨⟨Z459,(R Z7181 u105 105),Z459,Z459⟩,(R u32 Z1573 32),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6245⟩,⟨⟨Z737,(R Z7336 u105 105),Z737,Z737⟩,(R u116 Z1858 116),Z3617,(R Z6589 u122 122)⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z7491,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z4932,(R Z6829 u89 89)⟩,⟨⟨Z1316,(R (R Z7642 u89 89) u125 125),Z1316,Z1316⟩,(R u48 Z2362 48),Z5304,(R Z7013 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17135 ok17135)
