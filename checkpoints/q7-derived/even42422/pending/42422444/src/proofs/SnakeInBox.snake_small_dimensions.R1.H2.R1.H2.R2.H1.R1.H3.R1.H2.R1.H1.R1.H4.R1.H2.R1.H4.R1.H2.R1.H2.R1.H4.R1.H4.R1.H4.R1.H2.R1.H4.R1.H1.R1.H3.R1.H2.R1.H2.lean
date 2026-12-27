import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s24511 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 6863008545114027376684) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 76969169698828) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 108856349179942) (lf 135804116164759) (lf 135804116164759)) (lf 3260685)) (node (node (lf 1171471) (lf 90170758299668) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 7453367389375915655182) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 9002956971651933814852) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 32437673631771) (lf 945863684692525124) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564270279) (lf 6051225692985136201750) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 6715317483540607893520)) (node (node (lf 98967590600869) (lf 9224065665972369047560) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436448785) (lf 909811792090644506) (lf 5436448785) (lf 5436448785)) (lf 16712130777) (lf 9297870667660967264284))) (node (node (node (lf 319497) (lf 7896161326730020814902) (lf 319497) (lf 319497)) (node (lf 65424633159703) (lf 9002902897670079692812) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 1071965570347876390) (lf 16711885015) (lf 16711885015)) (lf 3408159)) (node (node (lf 82209907429036952849055752) (lf 891801246972297238) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292319) (lf 891795194289242132) (lf 12819292319) (lf 12819292319)) (lf 17114587355) (lf 3449251)) (node (node (lf 8043618172539944263818) (lf 5239505895649074839560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 981896882577490058) (lf 882787994900414486) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974449) (lf 6863008529720864587792)) (node (node (lf 12483674284) (lf 1071931485487153160) (lf 12483674284) (lf 12483674284)) (node (lf 185823505580115) (lf 7748542322750639390746) (lf 185823505580115) (lf 185823505580115)) (lf 139105067229403) (lf 9371756723147742019612))) (node (node (node (lf 756688309946753156) (lf 725162012505718792) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416622761) (lf 7453160223793056235534) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 1108019656671526950) (lf 67626072629275) (lf 67626072629275)) (lf 3506491)) (node (node (lf 1243022086335823893) (lf 1098966830100152346) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 2105529) (lf 3355754516) (lf 2105529) (lf 2105529)) (lf 1810641) (lf 3383707)) (node (node (lf 1302559) (lf 7305550239107557474312) (lf 1302559) (lf 1302559)) (node (lf 14027432133) (lf 7748515298953851863062) (lf 14027432133) (lf 14027432133)) (lf 136905641320661) (lf 8043483061248158040088)) (node (node (lf 97318390243469) (lf 7453376393276635529224) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 1071946878650040356) (lf 46734814781461) (lf 46734814781461)) (lf 16980599029) (lf 8043699236229295472668))) (node (node (node (lf 24740957921293) (lf 738678858970333196) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001528610971) (lf 9076536752677232869390) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407790235) (lf 1107996566926999602) (lf 138003407790235) (lf 138003407790235)) (lf 3391821)) (node (node (lf 963857191877664914) (lf 107762944606246) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 954875284410613892) (lf 909834881834975252) (lf 954875284410613892) (lf 954875284410613892)) (lf 16174882985) (lf 1135014320561684532)) (node (node (lf 8191210140627843104918) (lf 675614714251886600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912858267791) (lf 7748371185964799000602) (lf 114912858267791) (lf 114912858267791)) (lf 1684415537923154006) (lf 9371765728147973521432)) (node (node (lf 3288670225) (lf 9224479997138087886856) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269653364932) (lf 9224263839749136498724) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445881521099733975230) (lf 7527109338470707314718)))) (node (node (node (node (lf 1597579) (lf 8043708252224643252268) (lf 1597579) (lf 1597579)) (node (lf 134702591025317) (lf 945832893064986636) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 134148203626534) (lf 135804116066455) (lf 135804116066455)) (lf 3293461)) (node (node (lf 113809185431691) (lf 107762944606228) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980091053) (lf 9076680867865308987406) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 7748542346939895201862) (lf 14832804045) (lf 14832804045)) (lf 3309935)) (node (node (lf 1270064574955225115) (lf 1126007669787672644) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 13490495625) (lf 9002704744784033169430) (lf 13490495625) (lf 13490495625)) (lf 132507191861423) (lf 7822122127965194256400)) (node (node (lf 1324087980348211239) (lf 7305649318299359805448) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448521) (lf 7305793443383040573466) (lf 14027448521) (lf 14027448521)) (lf 136905641107641) (lf 8043537106642709839900))) (node (node (node (lf 581647) (lf 8043708259921224646714) (lf 581647) (lf 581647)) (node (lf 135252682408119) (lf 78067875872782) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368537) (lf 945866977925742630) (lf 14564368537) (lf 14564368537)) (lf 3211559)) (node (node (lf 7674566190327676371080) (lf 1098966829831716886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 17114325151) (lf 945840589646282772) (lf 17114325151) (lf 17114325151)) (lf 14967038111) (lf 3219847)) (node (node (lf 15944730714125) (lf 7231754255613330292744) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 1071939182068547606) (lf 42336231399437) (lf 42336231399437)) (lf 16846348531) (lf 9150404794865009737744)) (node (node (lf 1417261) (lf 882780298319118344) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 882795691481808932) (lf 133605361361107) (lf 133605361361107)) (lf 140204578660539) (lf 8043600157037493141532))) (node (node (node (lf 900812294652559497) (lf 141296371286024) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 693632410490978318) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 909834881834975282) (lf 138003542139083) (lf 138003542139083)) (lf 3473729)) (node (node (lf 2080579607) (lf 90170758414372) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 115454224154644) (lf 1630403) (lf 1630403)) (lf 2105561) (lf 878288799225069596)) (node (node (lf 52231030431771) (lf 9224011622776840503304) (lf 52231030431771) (lf 52231030431771)) (node (lf 13758931085) (lf 9224254824853300346902) (lf 13758931085) (lf 13758931085)) (lf 139104933028053) (lf 7526983234382605828120)) (node (node (lf 11611185293) (lf 9076689871766028861448) (lf 11611185293) (lf 11611185293)) (node (lf 102762974726248130400518164) (lf 7305793448880598712356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445872513900345000124) (lf 8855419025868775440412))) (node (node (node (lf 1207006483456327693) (lf 882794047046451212) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 4094124077) (lf 891790796242862094) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 7453376426261984362564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277139)) (node (node (lf 13745439023113) (lf 141300532297766) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393167559) (lf 1126007667169984532) (lf 118211393167559) (lf 118211393167559)) (lf 16107765928) (lf 981891933633462330)) (node (node (lf 270367) (lf 7748308125674411048968) (lf 270367) (lf 270367)) (node (lf 113813078204559) (lf 9224110711864247484442) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672183) (lf 8043681219631762702360)) (node (node (lf 11879702673) (lf 7231763265011608305676) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003847) (lf 9076707901557701165092) (lf 65426781003847) (lf 65426781003847)) (lf 1056893) (lf 9150422816960100646942)))) (node (node (node (node (lf 11074084997) (lf 7822257255745224917044) (lf 11074084997) (lf 11074084997)) (node (lf 134153036562613) (lf 891789696731332620) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076770979996205891734) (lf 909834881834975270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490073)) (node (node (lf 927828394321764490) (lf 134151224066068) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228309023) (lf 9002902898769591320590) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 9076743949046417866822) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 120407060603027) (lf 1107994370789785670) (lf 120407060603027) (lf 120407060603027)) (node (lf 1486237360290627659) (lf 7305649325995941199894) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 131957436039342) (lf 6862900443329807499280)) (node (node (lf 11879653541) (lf 9002749773083725561864) (lf 11879653541) (lf 11879653541)) (node (lf 16174948557) (lf 9002893898167406329882) (lf 16174948557) (lf 16174948557)) (lf 69827377979451) (lf 9297933718055750565916))) (node (node (node (lf 1122313) (lf 9298140900131284402234) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 945833992576466958) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1126010965704917030) (lf 1794139) (lf 1794139)) (lf 3162419)) (node (node (lf 10403111059) (lf 88521021112346) (lf 10403111059) (lf 10403111059)) (node (lf 1564849) (lf 882795691481792532) (lf 1564849) (lf 1564849)) (lf 778329) (lf 3342715)) (node (node (lf 51129237069837) (lf 9076428662987640897544) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027432139) (lf 882787994900512790) (lf 14027432139) (lf 14027432139)) (lf 2007157) (lf 7896107262643771342864)) (node (node (lf 11879686285) (lf 1125974681821003784) (lf 11879686285) (lf 11879686285)) (node (lf 8043744303020015894674) (lf 1071946878649942052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144052860663316666) (lf 7527109337371195686940))) (node (node (node (lf 13624254603) (lf 945844441561317384) (lf 13624254603) (lf 13624254603)) (node (lf 67624059232283) (lf 738668406764765198) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356819) (lf 1126007667169984562) (lf 138003676356819) (lf 138003676356819)) (lf 3293509)) (node (node (lf 5838725143) (lf 909817295487451172) (lf 5838725143) (lf 5838725143)) (node (lf 5167980613) (lf 137447141064724) (lf 5167980613) (lf 5167980613)) (lf 9445732885817342951584) (lf 981891931620196380)) (node (node (lf 86441664369572614550765582) (lf 74770146295816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 61028331806795) (lf 9224263832052555104278) (lf 61028331806795) (lf 61028331806795)) (lf 1135043461982863572) (lf 6862999526919656341528)) (node (node (lf 16040468655) (lf 9002920909869565952008) (lf 16040468655) (lf 16040468655)) (node (lf 134705007206611) (lf 9002893903664964468772) (lf 134705007206611) (lf 134705007206611)) (lf 115457138711704186634616894) (lf 8043537107742221467678))) (node (node (node (lf 95118293049477) (lf 725162012908371982) (lf 95118293049477) (lf 95118293049477)) (node (lf 8389107765) (lf 1098956382188912654) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 9076689904751377694788) (lf 6241869901) (lf 6241869901)) (lf 3424597)) (node (node (lf 101715094462601) (lf 107762944606258) (lf 101715094462601) (lf 101715094462601)) (node (lf 117661570228418) (lf 1098987168514752532) (lf 117661570228418) (lf 117661570228418)) (lf 16980517037) (lf 1117009268907638868)) (node (node (lf 1319071) (lf 693629111956094984) (lf 1319071) (lf 1319071)) (node (lf 122609439662223) (lf 909811792090546202) (lf 122609439662223) (lf 122609439662223)) (lf 1144050661371822262) (lf 6641539521041959993372)) (node (node (lf 16174686353) (lf 675616912469835788) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 9076743930354720194596) (lf 119311441748167) (lf 119311441748167)) (lf 2105597) (lf 8855419026968287068190)))) (node (node (node (node (lf 13221798021) (lf 9150539922645040398388) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 7305793435686459179020) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1107993268392067110) (lf 5973286937) (lf 5973286937)) (lf 3293467)) (node (node (lf 44531361898509) (lf 738678859641421846) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325103) (lf 9224470993237368012814) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 9076743951245441122378) (lf 6375989279) (lf 6375989279)) (lf 3252619)) (node (node (lf 120409073901723) (lf 1108000967859552338) (lf 120409073901723) (lf 120409073901723)) (node (lf 120410416455883) (lf 9002749780780306956310) (lf 120410416455883) (lf 120410416455883)) (lf 13577380161132323012656) (lf 7379508356586416799760)) (node (node (lf 12416524425) (lf 882780298319020040) (lf 12416524425) (lf 12416524425)) (node (lf 16174948497) (lf 7748524308352129875994) (lf 16174948497) (lf 16174948497)) (lf 13946306041455445753914) (lf 7379508363183486566428))) (node (node (node (lf 40133852274697) (lf 9371927887421373104206) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 675618011981463566) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 1126015363751493670) (lf 67626341195803) (lf 67626341195803)) (lf 3309875)) (node (node (lf 29139004497941) (lf 909815645750247450) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548449) (lf 1071946878649925652) (lf 1548449) (lf 1548449)) (lf 1827033) (lf 3441021)) (node (node (lf 121506572230797) (lf 6051171642093026263048) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713566560397) (lf 1098960780235522070) (lf 112713566560397) (lf 112713566560397)) (lf 8121131061) (lf 6641530511643681980440)) (node (node (lf 1417381) (lf 8781532959386884407304) (lf 1417381) (lf 1417381)) (node (lf 1744981) (lf 882795691481907236) (lf 1744981) (lf 1744981)) (lf 14020102025499227619420) (lf 9150422815860589019164))) (node (node (node (lf 1269899) (lf 1125988426656464904) (lf 1269899) (lf 1269899)) (node (lf 16845873339) (lf 7453223274187839537166) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356763) (lf 1098987168514752562) (lf 138003676356763) (lf 138003676356763)) (lf 3244363)) (node (node (lf 118208171532435) (lf 1107975679092113444) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111747289221) (lf 130849266090004) (lf 117111747289221) (lf 117111747289221)) (lf 958501) (lf 981891931754414110)) (node (node (lf 122606218076303) (lf 945830694041583624) (lf 122606218076303) (lf 122606218076303)) (node (lf 61028197556239) (lf 738675004639838234) (lf 61028197556239) (lf 61028197556239)) (lf 1135043461982617780) (lf 9297969744653746339864)) (node (node (lf 131404458745999) (lf 9002956938666584981512) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406084) (lf 7748524313849688014884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204578824383) (lf 6862999530218191224862))) (node (node (node (lf 7527046280383705464964) (lf 882794047180668942) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107381) (lf 891790796242960398) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 9002920942854914785348) (lf 8389369941) (lf 8389369941)) (lf 3408225)) (node (node (lf 972865490711134344) (lf 134151224066098) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 119310502125765) (lf 1071972167417741332) (lf 119310502125765) (lf 119310502125765)) (lf 16913399980) (lf 7379382255796850196496)) (node (node (lf 1351717) (lf 7453178234893030866952) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 1107970178647638042) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440393817) (lf 7822131141761518780444)) (node (node (lf 1482805) (lf 7305649320498383061004) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 9076897052742051069988) (lf 135804250415255) (lf 135804250415255)) (lf 3482023) (lf 7379508369780556333096))))) (node (node (node (node (node (lf 1204357) (lf 8043600165833586163756) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 882782497342275596) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 111055640870950) (lf 135804653068487) (lf 135804653068487)) (lf 3326221)) (node (node (lf 2080514063) (lf 141298250317844) (lf 2080514063) (lf 2080514063)) (node (lf 12685058205) (lf 7748515294555805351950) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 9076743947946906239044) (lf 14832853197) (lf 14832853197)) (lf 3539297)) (node (node (lf 50029859676187) (lf 1071964474259128388) (lf 50029859676187) (lf 50029859676187)) (node (lf 13490512009) (lf 7231817313704694988822) (lf 13490512009) (lf 13490512009)) (lf 1648386740367253550) (lf 6862891436130552741904)) (node (node (lf 94569275629700) (lf 738665108229881864) (lf 94569275629700) (lf 94569275629700)) (node (lf 5436416017) (lf 945840589646479386) (lf 5436416017) (lf 5436416017)) (lf 16712130745) (lf 9371657643955939688476))) (node (node (node (lf 581641) (lf 8043681238323460374586) (lf 581641) (lf 581641)) (node (lf 135802102669463) (lf 9002920912068589207564) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 1098987168514752550) (lf 14564384921) (lf 14564384921)) (lf 3440927)) (node (node (lf 79724190736521) (lf 909815645481811990) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325175) (lf 945838390622994452) (lf 17114325175) (lf 17114325175)) (lf 14967070879) (lf 3473785)) (node (node (lf 8043618171440365453450) (lf 5534653800828964536328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 981897982089117834) (lf 891795194289373206) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577896691) (lf 7379517363785671557136)) (node (node (lf 11678351498) (lf 1098953083654029320) (lf 11678351498) (lf 11678351498)) (node (lf 185823505596499) (lf 9002920919765170602010) (lf 185823505596499) (lf 185823505596499)) (lf 139105067229371) (lf 6863008536317934354460))) (node (node (node (lf 900803498022609028) (lf 725164211529007112) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416622745) (lf 7748308128972945932302) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 1126034055449444390) (lf 121510733439179) (lf 121510733439179)) (lf 3350935)) (node (node (lf 1243039680132481045) (lf 1107974029354909722) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1450145) (lf 107756703236116) (lf 1450145) (lf 1450145)) (lf 2105565) (lf 3408255)) (node (node (lf 17044242358287) (lf 7453124191697502322696) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027432077) (lf 8781532967083465801750) (lf 14027432077) (lf 14027432077)) (lf 136905641320629) (lf 6641539518842936737816)) (node (node (lf 11879686309) (lf 7748524298456525225992) (lf 11879686309) (lf 11879686309)) (node (lf 64327135158293) (lf 1098968476816916516) (lf 64327135158293) (lf 64327135158293)) (lf 139105067049149) (lf 7822347314543632957468))) (node (node (node (lf 42333143965709) (lf 1157515273583230988) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845856923) (lf 9224110705267177717774) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675210) (lf 1098993765584617522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162451)) (node (node (lf 963870386017198226) (lf 108856349081633) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630279) (lf 945863679390810132) (lf 1630279) (lf 1630279)) (lf 16711753897) (lf 1144021519816441908)) (node (node (lf 8191210140627843104910) (lf 7231799291609604079624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 131405666967695) (lf 8781388854094412939290) (lf 131405666967695) (lf 131405666967695)) (lf 1684412239320891446) (lf 8043618169236979400728)) (node (node (lf 7583703057) (lf 6051171644292049518604) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854716100) (lf 7748542328248197529636) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445881521099197104318) (lf 7822257243650597011486)))) (node (node (node (node (lf 1597587) (lf 9298140892434703007788) (lf 1597587) (lf 1597587)) (node (lf 134702859460773) (lf 1098955282677284876) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571270) (lf 135247849472038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326229)) (node (node (lf 113811198713999) (lf 108862456250388) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341815) (lf 9224254820455253835790) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 9002920943954426413126) (lf 16980353237) (lf 16980353237)) (lf 3342703)) (node (node (lf 1270064576834273307) (lf 909835987185123398) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 14027399305) (lf 738672804811276310) (lf 14027399305) (lf 14027399305)) (lf 140203773255855) (lf 8043483056850111528976)) (node (node (lf 1384489) (lf 7453223270889304653832) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 7453367395972985421850) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812229816) (lf 6715389547731715719196))) (node (node (node (lf 319511) (lf 8043735281518988918842) (lf 319511) (lf 319511)) (node (lf 1107989974287310998) (lf 78068681179150) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885001) (lf 1071967769371164710) (lf 16711885001) (lf 16711885001)) (lf 3457321)) (node (node (lf 7674638256168252850316) (lf 1107974029086474262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96718788214909369626001440) (lf 1125984577425457172) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587343) (lf 3244411)) (node (node (lf 33537051025429) (lf 7305541231908302716936) (lf 33537051025429) (lf 33537051025429)) (node (lf 12249052440094493458444) (lf 1098960780235423766) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16577880275) (lf 9371765723749927010320)) (node (node (lf 1351112876781576204) (lf 891787497708077064) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 120410819158163) (lf 891802890870767652) (lf 120410819158163) (lf 120410819158163)) (lf 138005018534075) (lf 8855256896282189807644))) (node (node (node (lf 9597722763) (lf 88519813251080) (lf 9597722763) (lf 9597722763)) (node (lf 16711622809) (lf 7231817309306648477710) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 945863679390810162) (lf 121510733373595) (lf 121510733373595)) (lf 3506497)) (node (node (lf 47830836387863) (lf 882795697723179044) (lf 47830836387863) (lf 47830836387863)) (node (lf 1663171) (lf 130849265991700) (lf 1663171) (lf 1663171)) (lf 1777825) (lf 878301993364799516)) (node (node (lf 86440483642843358226989070) (lf 693629111150739464) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14832738445) (lf 7453376400973216923670) (lf 14832738445) (lf 14832738445)) (lf 139104933028021) (lf 7822131139562495524888)) (node (node (lf 1433647) (lf 9224263824355973709832) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 7453367401470543560740) (lf 119311307530437) (lf 119311307530437)) (lf 2089087) (lf 9150566931048665137180))) (node (node (node (lf 1207006484530167821) (lf 891801246301208588) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4094124061) (lf 909805195020779534) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 7748524331441874059332) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293523)) (node (node (lf 84628054252200188107210772) (lf 111061479538726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 963883583378350274) (lf 909835981346619412) (lf 963883583378350274) (lf 963883583378350274)) (lf 16644636840) (lf 981897981551394894)) (node (node (lf 270365) (lf 9002686722688942260232) (lf 270365) (lf 270365)) (node (lf 122609439694991) (lf 84665751093274) (lf 122609439694991) (lf 122609439694991)) (lf 135805995245751) (lf 7822347312344609701912)) (node (node (lf 16174686383) (lf 7305550241306580729868) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 9224281854147646013476) (lf 47834326425623) (lf 47834326425623)) (lf 1056889) (lf 9297996769550045495326)))) (node (node (node (node (lf 13221568645) (lf 8043618184630142189620) (lf 13221568645) (lf 13221568645)) (node (lf 134152768102564) (lf 1071933684510507020) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798002144061472918) (lf 945863679390810150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522841)) (node (node (lf 927837190414786698) (lf 135250735710228) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8523341879) (lf 9224263827654508593166) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 9224317901636362715206) (lf 6376087639) (lf 6376087639)) (lf 3506545)) (node (node (lf 102814874558603) (lf 945866983227408458) (lf 102814874558603) (lf 102814874558603)) (node (lf 181424653697099) (lf 7453223278585886048278) (lf 181424653697099) (lf 181424653697099)) (lf 1144046262788145326) (lf 7379409277394614468624)) (node (node (lf 101716168319113) (lf 9076536749378697986056) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432081) (lf 9076680874462378754074) (lf 14027432081) (lf 14027432081)) (lf 68727731871803) (lf 9371720694350722990108))) (node (node (node (lf 1677860873) (lf 9371927876426256826426) (lf 1677860873) (lf 1677860873)) (node (lf 3825639449) (lf 1098956382188765198) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278219) (lf 1071972167417741350) (lf 51133398278219) (lf 51133398278219)) (lf 3195187)) (node (node (lf 14161207443) (lf 88521021210650) (lf 14161207443) (lf 14161207443)) (node (lf 1564833) (lf 891802890870751252) (lf 1564833) (lf 1564833)) (lf 778321) (lf 3375485)) (node (node (lf 51131384569883) (lf 9224002615577585745928) (lf 51131384569883) (lf 51131384569883)) (node (lf 114912724082829) (lf 891795194289471510) (lf 114912724082829) (lf 114912724082829)) (lf 8389599349) (lf 8043681215233716191248)) (node (node (lf 1450157) (lf 7305793433487435923464) (lf 1450157) (lf 1450157)) (node (lf 8929188018558074372242) (lf 1098968476816818212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1135045111048782010) (lf 7822257242551085383708))) (node (node (node (lf 10403045515) (lf 1071945231127920648) (lf 10403045515) (lf 10403045515)) (node (lf 67623924949019) (lf 738668407570071566) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066907) (lf 909835981346619442) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 118207768879251) (lf 945846092506480676) (lf 118207768879251) (lf 118207768879251)) (node (lf 5704884293) (lf 107756703334420) (lf 5704884293) (lf 5704884293)) (lf 1990851) (lf 878301993499017246)) (node (node (lf 87421577519247) (lf 882780298318872584) (lf 87421577519247) (lf 87421577519247)) (node (lf 61028197556295) (lf 9076743922658138800150) (lf 61028197556295) (lf 61028197556295)) (lf 1135043461982863540) (lf 7379508360984463310872)) (node (node (lf 12819226767) (lf 9076707886164538376200) (lf 12819226767) (lf 12819226767)) (node (lf 134704470319301) (lf 9076680879959936892964) (lf 134704470319301) (lf 134704470319301)) (lf 115457138711704186097745982) (lf 6715389548831227346974))) (node (node (node (lf 112711552835717) (lf 725164211931660302) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094009373) (lf 1107963581577871374) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 9224263857341322543172) (lf 8389369947) (lf 8389369947)) (lf 3539285)) (node (node (lf 119307280507017) (lf 108862456250418) (lf 119307280507017) (lf 119307280507017)) (node (lf 1646665) (lf 1107994367903711252) (lf 1646665) (lf 1646665)) (lf 16174915757) (lf 981902379597906006)) (node (node (lf 1319069) (lf 693629112761401352) (lf 1319069) (lf 1319069)) (node (lf 131405532684431) (lf 945840589646381082) (lf 131405532684431) (lf 131405532684431)) (lf 1117028513516011702) (lf 6715326497336932417564)) (node (node (lf 168228903354419) (lf 738667307253137420) (lf 168228903354419) (lf 168228903354419)) (node (lf 119311441748119) (lf 9224317882944665042980) (lf 119311441748119) (lf 119311441748119)) (lf 2105593) (lf 9150566932148176764958)))) (node (node (node (node (lf 882795696314450053) (lf 9298113875234985246772) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 30239992635415) (lf 9224254819355742208012) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 1126007667169984550) (lf 8120901657) (lf 8120901657)) (lf 3326235)) (node (node (lf 44531361882121) (lf 88520752676886) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819325087) (lf 738672804676943892) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 9224471026222716846154) (lf 8523603999) (lf 8523603999)) (lf 3309943)) (node (node (lf 6862900449933387776138) (lf 1099009161767583854) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 981897982156300482) (lf 9076536757075279380502) (lf 981897982156300482) (lf 981897982156300482)) (lf 1657395039200477232) (lf 7822230214356251344912)) (node (node (lf 828759099802157192) (lf 891787497707978760) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1728595) (lf 9002902905366661087258) (lf 1728595) (lf 1728595)) (lf 1702428837122097210) (lf 7822230220953321111580))) (node (node (node (lf 40134926082057) (lf 88521021857818) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 675618012786769934) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1099009158747635750) (lf 67626072694859) (lf 67626072694859)) (lf 3326259)) (node (node (lf 46731190542357) (lf 945844442769276954) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105533) (lf 1098968476816801812) (lf 2105533) (lf 2105533)) (lf 1827025) (lf 3473789)) (node (node (lf 846764701413228684) (lf 639585916427550728) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14832738507) (lf 1107967979624480790) (lf 14832738507) (lf 14832738507)) (lf 8389566549) (lf 6715317487938654404632)) (node (node (lf 12684992653) (lf 9002893888271801679880) (lf 12684992653) (lf 12684992653)) (node (lf 48933972369429) (lf 891802890870865956) (lf 48933972369429) (lf 48933972369429)) (lf 14020102025499227619388) (lf 9297996768450533867548))) (node (node (node (lf 13624369291) (lf 88520081440780) (lf 13624369291) (lf 13624369291)) (node (lf 138001394393243) (lf 7748371179367729233934) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 1107994367903711282) (lf 138003407855819) (lf 138003407855819)) (lf 3260747)) (node (node (lf 118209782145171) (lf 1125990077601628196) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284611965122) (lf 134148203626516) (lf 954875284611965122) (lf 954875284611965122)) (lf 565285) (lf 954870335466537012)) (node (node (lf 105014031999119) (lf 1098953083653881864) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912858300615) (lf 7231862351899992031258) (lf 114912858300615) (lf 114912858300615)) (lf 2023543) (lf 7379517368183718068248)) (node (node (lf 1071961176731410574) (lf 9076743914961557405704) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 990910679573217476) (lf 8781541981979301953572) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204578693311) (lf 7822230222052832739358))) (node (node (node (lf 7527046286980976582794) (lf 1098966829294845966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685107373) (lf 945833992576712718) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 9076707919149887209540) (lf 8389369933) (lf 8389369933)) (lf 3440993)) (node (node (lf 972878685320454294) (lf 891820489163980868) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13490512069) (lf 1108000964973576212) (lf 13490512069) (lf 13490512069)) (lf 16107798700) (lf 7822104113566684741648)) (node (node (lf 1315079681447624741) (lf 7748326140072920563720) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8781650092566125297806) (lf 1125984577425555482) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710125068344) (lf 8043492070646436053020)) (node (node (lf 33538661834773) (lf 7748371178268217606156) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631495) (lf 9224471005331995918372) (lf 122609976631495) (lf 122609976631495)) (lf 3514795) (lf 7379517376979811090472))))) (node (node (node (node (node (lf 1597573) (lf 9150404810258172526636) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 891789696731234316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 115454224252966) (lf 122609976533143) (lf 122609976533143)) (lf 3490065)) (node (node (lf 25840603766799) (lf 10804838420) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 8781532962685419290638) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 9224317900536851087428) (lf 16980353243) (lf 16980353243)) (lf 3211631)) (node (node (lf 50031738724379) (lf 1098986072023400516) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399365) (lf 7305604289999667413014) (lf 14027399365) (lf 14027399365)) (lf 1648386740299874350) (lf 7379400270195359711248)) (node (node (lf 98967322140804) (lf 738665109035188232) (lf 98967322140804) (lf 98967322140804)) (node (lf 7583965201) (lf 1107970178647736346) (lf 7583965201) (lf 7583965201)) (lf 16712114393) (lf 6862945485923151052828))) (node (node (node (lf 188431) (lf 8043699252721969889338) (lf 188431) (lf 188431)) (node (lf 135802505322647) (lf 9076707888363561631756) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 1107994367903711270) (lf 14564368585) (lf 14564368585)) (lf 3490079)) (node (node (lf 114908697059465) (lf 945844442500841494) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819226783) (lf 738675003700232212) (lf 12819226783) (lf 12819226783)) (lf 14967038159) (lf 3506553)) (node (node (lf 8043618172539877081226) (lf 5682227753418909384712) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1679437) (lf 909809593067290646) (lf 1679437) (lf 1679437)) (lf 16846332147) (lf 7527091316375616405520)) (node (node (lf 12483657866) (lf 1107960283042988040) (lf 12483657866) (lf 12483657866)) (node (lf 120410953392339) (lf 9224470999834437779482) (lf 120410953392339) (lf 120410953392339)) (lf 139105067032763) (lf 7527091322972686172188))) (node (node (node (lf 900812294115631236) (lf 738678858701897736) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16711622837) (lf 9002686725987477143566) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 1126035154961088550) (lf 138003542139091) (lf 138003542139091)) (lf 3408193)) (node (node (lf 1243039680132513813) (lf 1125988427864424474) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9445588753034933305504) (lf 108856349081620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1810593) (lf 3473791)) (node (node (lf 52228882915351) (lf 7748272096877392019464) (lf 52228882915351) (lf 52228882915351)) (node (lf 14832738501) (lf 9002893895968383074326) (lf 14832738501) (lf 14832738501)) (lf 139104664576213) (lf 6862900447727854010392)) (node (node (lf 103915460010125) (lf 8781541966586139164680) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 1107975676205875236) (lf 64327135043605) (lf 64327135043605)) (lf 16980549853) (lf 8043708243428550230044))) (node (node (node (lf 42334217707533) (lf 88520081588236) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065261210) (lf 78068681326606) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191345281055680184474) (lf 1108000964973576242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195219)) (node (node (lf 963870386419859607) (lf 108862456250406) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 5839118407) (lf 1098986069003108372) (lf 5839118407) (lf 5839118407)) (lf 16644964552) (lf 963877534855512118)) (node (node (lf 8191210140627843072142) (lf 7305586267904576503816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 122609439695047) (lf 9002749782979330211866) (lf 122609439695047) (lf 122609439695047)) (lf 1684415537855774774) (lf 7822320290746845429784)) (node (node (lf 11879702701) (lf 639588115450806284) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 8781559996377811468324) (lf 1761367) (lf 1761367)) (lf 9445881518900173848766) (lf 8043618172535514284062)))) (node (node (node (node (lf 106662426919044) (lf 8043591159733843034158) (lf 106662426919044) (lf 106662426919044)) (node (lf 103366442524836) (lf 1125976880844161036) (lf 103366442524836) (lf 103366442524836)) (node (lf 8191327264458147414166) (lf 137447141163046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375385)) (node (node (lf 113811198828687) (lf 111061479538708) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341791) (lf 7453376396575170412558) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 9224281872839343685702) (lf 14832803997) (lf 14832803997)) (lf 3408241)) (node (node (lf 1270064576834289691) (lf 945864784204152902) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 7969930299079227113608) (lf 738672805616582678) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139654084813006) (lf 9371648630159615164432)) (node (node (lf 10920724719606218129416) (lf 7748371176069194350600) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027448465) (lf 7748515301152875118618) (lf 14027448465) (lf 14027448465)) (lf 2056315) (lf 6862963500321660567580))) (node (node (node (lf 581655) (lf 8855419042361449857082) (lf 581655) (lf 581655)) (node (lf 135252279746710) (lf 882783596853755918) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564270233) (lf 1098989367538040870) (lf 14564270233) (lf 14564270233)) (lf 3391789)) (node (node (lf 7674638256168252850312) (lf 1125988427595989014) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564861) (lf 90162503909396) (lf 1564861) (lf 1564861)) (lf 14966972575) (lf 3277179)) (node (node (lf 51129237069845) (lf 7453115184498247565320) (lf 51129237069845) (lf 51129237069845)) (node (lf 12249052440094493409292) (lf 1107967979624382486) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16846315731) (lf 8043618164838932889616)) (node (node (lf 11068316686594672459788) (lf 909801896485994504) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133605361377491) (lf 909817289648685092) (lf 133605361377491) (lf 133605361377491)) (lf 1144052860663513306) (lf 9150404801462079504412))) (node (node (node (lf 10403029131) (lf 882794046778015752) (lf 10403029131) (lf 10403029131)) (node (lf 9150418326558640242840) (lf 7305604285601620901902) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003542139035) (lf 1098986069003108402) (lf 138003542139035) (lf 138003542139035)) (lf 3522881)) (node (node (lf 3691192343) (lf 1157532867380150308) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 134148203528212) (lf 1728707) (lf 1728707)) (lf 2105553) (lf 878304192388087836)) (node (node (lf 86441664234464075638292494) (lf 738665108095533064) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8117504253868195217548) (lf 7748524306153106620438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641074869) (lf 8043492068447412797464)) (node (node (lf 61026049777679) (lf 7748542312855034740744) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771155) (lf 7748515306650433257508) (lf 134704738771155) (lf 134704738771155)) (lf 69827243729007) (lf 9298140883638609985564))) (node (node (node (lf 95117487743115) (lf 1098966829160628236) (lf 95117487743115) (lf 95117487743115)) (node (lf 8389107771) (lf 945833992576614414) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 8781541999571487998020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342675)) (node (node (lf 84628054252200188107210760) (lf 115459526115366) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113263121064130) (lf 945864778902454292) (lf 113263121064130) (lf 113263121064130)) (lf 136355549610152) (lf 963886881576763476)) (node (node (lf 270361) (lf 9224047651573859532808) (lf 270361) (lf 270361)) (node (lf 131405532717199) (lf 882790193923670042) (lf 131405532717199) (lf 131405532717199)) (lf 140204310192311) (lf 6198817663272125448220)) (node (node (lf 11879686313) (lf 9002650696090946486284) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003799) (lf 8781596025174830497828) (lf 65426781003799) (lf 65426781003799)) (lf 1056881) (lf 9371783745845017919518)))) (node (node (node (node (lf 11074117765) (lf 7822347327737772490804) (lf 11074117765) (lf 11074117765)) (node (lf 134153036538020) (lf 1098955282677383180) (lf 134153036538020) (lf 134153036538020)) (node (lf 9076798001593970114710) (lf 1071964470836232230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 927837191354310794) (lf 137449758998548) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341855) (lf 9002920913168100835342) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 9224471024023693590598) (lf 8523604059) (lf 8523604059)) (lf 3539313)) (node (node (lf 120409073885339) (lf 1098989370558283850) (lf 120409073885339) (lf 120409073885339)) (node (lf 181425459003467) (lf 7748371183765775745046) (lf 181425459003467) (lf 181425459003467)) (lf 139654017433774) (lf 8043492064049366286352)) (node (node (lf 12416524453) (lf 9224110701968642834440) (lf 12416524453) (lf 12416524453)) (node (lf 16174948553) (lf 9224254827052323602458) (lf 16174948553) (lf 16174948553)) (lf 69827243499579) (lf 7822203199355556839452))) (node (node (node (lf 2751602697) (lf 8043708269816829296716) (lf 2751602697) (lf 2751602697)) (node (lf 3825541145) (lf 5682272792713718054926) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 1098993765584617510) (lf 67626206978075) (lf 67626206978075)) (lf 3227955)) (node (node (lf 14161240211) (lf 882794047985975322) (lf 14161240211) (lf 14161240211)) (node (lf 1548473) (lf 909817289648668692) (lf 1548473) (lf 1548473)) (lf 106390194915959185433296928) (lf 3391869)) (node (node (lf 85837127663781805736280084) (lf 639585915219591176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 121509793849541) (lf 909809593067388950) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867093) (lf 8043708236831480463376)) (node (node (lf 12684992677) (lf 7453367386077380771848) (lf 12684992677) (lf 12684992677)) (node (lf 8929206032956583854226) (lf 1107975676205776932) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1144052310303523002) (lf 8043618171436002656284))) (node (node (node (lf 1171595) (lf 1098966828892192776) (lf 1171595) (lf 1171595)) (node (lf 11585104751533025091610) (lf 7231862345302922264590) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356811) (lf 945864778902454322) (lf 138003676356811) (lf 138003676356811)) (lf 3162443)) (node (node (lf 118208171548823) (lf 1098968479837356068) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459212463857270853) (lf 108856349179924) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1982658) (lf 878304192522305566)) (node (node (lf 105014032031895) (lf 891787497707831304) (lf 105014032031895) (lf 105014032031895)) (node (lf 43435743043599) (lf 9076897045045469675542) (lf 43435743043599) (lf 43435743043599)) (lf 1117027414004367540) (lf 7822230218754297856024)) (node (node (lf 16040583343) (lf 9224281838754483224584) (lf 16040583343) (lf 16040583343)) (node (lf 134704738771141) (lf 9224254832549881741348) (lf 134704738771141) (lf 134704738771141)) (lf 140204578889967) (lf 6862963501421172195358))) (node (node (node (lf 6346382602072256233604) (lf 738678859104550926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389107757) (lf 1125977980355788814) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 7748542345840383574084) (lf 6241869853) (lf 6241869853)) (lf 3318163)) (node (node (lf 119309428007063) (lf 111061479538738) (lf 119309428007063) (lf 119309428007063)) (node (lf 40136939708425) (lf 1126008766681628692) (lf 40136939708425) (lf 40136939708425)) (lf 16980222125) (lf 1080981571400237142)) (node (node (lf 1319065) (lf 7231817306008113594376) (lf 1319065) (lf 1319065)) (node (lf 131406606491791) (lf 1071941381091803162) (lf 131406606491791) (lf 131406606491791)) (lf 1144050111280234678) (lf 6862900449926877265948)) (node (node (lf 168229171789875) (lf 738667308058443788) (lf 168229171789875) (lf 168229171789875)) (node (lf 135804250415303) (lf 9076870031144286797860) (lf 135804250415303) (lf 135804250415303)) (lf 2105585) (lf 9298140884738121613342)))) (node (node (node (node (lf 122889) (lf 8043618185729653817398) (lf 122889) (lf 122889)) (node (lf 65424633258023) (lf 7453376395475658784780) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 909835981346619430) (lf 14564384981) (lf 14564384981)) (lf 3490077)) (node (node (lf 82209907429036952849072140) (lf 88520752775190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325179) (lf 82465922400276) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 9224480033421971603530) (lf 14967070935) (lf 14967070935)) (lf 3408249)) (node (node (lf 8043492070650799079562) (lf 1108019659557224564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8043708269824413548682) (lf 9224110709665224228886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1974511) (lf 8043591143241168617488)) (node (node (lf 12550791341) (lf 909801896485896200) (lf 12550791341) (lf 12550791341)) (node (lf 1522266157846528083) (lf 9076689881661633511450) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1702429936633724986) (lf 8043591149838238384156))) (node (node (node (lf 110510650499205) (lf 725156514947497992) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416639129) (lf 7231799294908138962958) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 1108016358136594470) (lf 50033349713947) (lf 50033349713947)) (lf 3391797)) (node (node (lf 46732801155093) (lf 1157540563290570778) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515697) (lf 1107975676205760532) (lf 1515697) (lf 1515697)) (lf 1826977) (lf 3506557)) (node (node (lf 990895282853224602) (lf 639585917232857096) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 121509793849485) (lf 7305793441184017317910) (lf 121509793849485) (lf 121509793849485)) (lf 8389566517) (lf 6862891440528599253016)) (node (node (lf 1548461) (lf 9076680864566774104072) (lf 1548461) (lf 1548461)) (node (lf 51132995624981) (lf 909817289648783396) (lf 51132995624981) (lf 51132995624981)) (lf 14020102025499227422780) (lf 9371783744745506291740))) (node (node (node (lf 1663115) (lf 725162012774154252) (lf 1663115) (lf 1663115)) (node (lf 12819325083) (lf 8781388847497343172622) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 1126008766681628722) (lf 120410684874907) (lf 120410684874907)) (lf 3293515)) (node (node (lf 118209782210711) (lf 1157562554194542628) (lf 118209782210711) (lf 118209782210711)) (node (lf 918844288368394372) (lf 135247849472020) (lf 918844288368394372) (lf 918844288368394372)) (lf 16712081609) (lf 981891933230809140)) (node (node (lf 122606218043535) (lf 6051207670890045292552) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912858300559) (lf 7305649328194964455450) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255) (lf 7527091320773662916632)) (node (node (lf 3288702993) (lf 9224317867551502254088) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716114) (lf 9002902910864219226148) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445881521099734106334) (lf 8043591150937750011934))) (node (node (node (lf 7527046286980775231620) (lf 88520752545812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685107357) (lf 1107963581577969678) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 9224281871739832057924) (lf 6241755165) (lf 6241755165)) (lf 3473761)) (node (node (lf 972878685320454280) (lf 891820487016497220) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 110514274869385) (lf 1126015363751493652) (lf 110514274869385) (lf 110514274869385)) (lf 16913105068) (lf 5829873768000938803216)) (node (node (lf 99517413531813) (lf 9002704737087451774984) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125265038) (lf 882790193923768346) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712130805) (lf 8855148809891132719132)) (node (node (lf 29140480991253) (lf 9076536751577721241612) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 9224480012531250675748) (lf 135804116164807) (lf 135804116164807)) (lf 3547567) (lf 8043618178033072422952))))) (node (node (node (node (node (lf 1204363) (lf 8043618180232095678508) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593222676) (lf 909804095509151756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068439) (lf 130849266090022) (lf 135804653068439) (lf 135804653068439)) (lf 3178773)) (node (node (lf 5301854223) (lf 10804936724) (lf 5301854223) (lf 5301854223)) (node (lf 12684992669) (lf 9002893891570336563214) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 9224480030123436720196) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 50031738740763) (lf 1157559257807093828) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564270277) (lf 7748326147769501958166) (lf 14564270277) (lf 14564270277)) (lf 140203907735727) (lf 7600761199080276983824)) (node (node (lf 98967590576260) (lf 7231862342004387381256) (lf 98967590576260) (lf 98967590576260)) (node (lf 14027448525) (lf 1125984577425653786) (lf 14027448525) (lf 14027448525)) (lf 16712114361) (lf 7379454319987958022172))) (node (node (node (lf 319503) (lf 9298077849736501100602) (lf 319503) (lf 319503)) (node (lf 104465954168982) (lf 738668406630416398) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885013) (lf 1126008766681628710) (lf 16711885013) (lf 16711885013)) (lf 3178789)) (node (node (lf 114908697043081) (lf 1071945232067444758) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114325167) (lf 891797393312530452) (lf 17114325167) (lf 17114325167)) (lf 17114587351) (lf 3187075)) (node (node (lf 1286173) (lf 630578717172793352) (lf 1286173) (lf 1286173)) (node (lf 44535388921869) (lf 945838390623125526) (lf 44535388921869) (lf 44535388921869)) (lf 16443662547) (lf 8043600150440423374864)) (node (node (lf 12483674250) (lf 1125974681820905480) (lf 12483674250) (lf 12483674250)) (node (lf 133605092925651) (lf 90163309232164) (lf 133605092925651) (lf 133605092925651)) (lf 140204578857147) (lf 7896026204447548293148))) (node (node (node (lf 900812294652502148) (lf 88519813152776) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416524441) (lf 6051225688587089690638) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439131) (lf 891820483057057842) (lf 121510733439131) (lf 121510733439131)) (lf 3440961)) (node (node (lf 1237015) (lf 90170758316068) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 111055640772628) (lf 1614019) (lf 1614019)) (lf 1777873) (lf 963877532305375248)) (node (node (lf 52228882915343) (lf 9002650693891923230728) (lf 52228882915343) (lf 52228882915343)) (node (lf 121509793800333) (lf 9076680872263355498518) (lf 121509793800333) (lf 121509793800333)) (lf 139104664576181) (lf 7379409281792660979736)) (node (node (lf 12684992677) (lf 9002902895471056437256) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632852) (lf 1125990074983792676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549821) (lf 8043735265026314502172))) (node (node (node (lf 42334217805837) (lf 88520081686540) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124085) (lf 882783596853903374) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 1126035154961088562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227987)) (node (node (lf 963870386419851410) (lf 108860308766758) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1468220762757857351) (lf 1107993268392067092) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16644964520) (lf 981891933365026870)) (node (node (lf 1318945) (lf 7453160220494521352200) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 9076536759274302636058) (lf 131405532717255) (lf 131405532717255)) (lf 140204444672243) (lf 7896107267041817853976)) (node (node (lf 11879702697) (lf 639588116256112652) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254355) (lf 9002920925262728740900) (lf 65426915254355) (lf 65426915254355)) (lf 1056895) (lf 8855274911780210950174)))) (node (node (node (node (lf 9463472261) (lf 9371765743541136310324) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675520925860) (lf 882782497342373900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571222) (lf 891820483057057830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 783713206245908618) (lf 115459526115348) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8523341883) (lf 7748524301755060109326) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 9002956972751445442630) (lf 16980353229) (lf 16980353229)) (lf 3457393)) (node (node (lf 102814874558611) (lf 1098987171535028294) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663051) (lf 7231862349700968775702) (lf 1663051) (lf 1663051)) (lf 139654084812974) (lf 6715326490739862650896)) (node (node (lf 97318121808009) (lf 8781388844198808289288) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432137) (lf 8781532969282489057306) (lf 14027432137) (lf 14027432137)) (lf 69827377979483) (lf 8043555121041219354652))) (node (node (node (lf 581671) (lf 9150566947541339553850) (lf 581671) (lf 581671)) (node (lf 135252682399894) (lf 891790796242714638) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711884953) (lf 1107996566926999590) (lf 16711884953) (lf 16711884953)) (lf 3457325)) (node (node (lf 7674638256168252833928) (lf 738678859909857306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564857) (lf 90163309215764) (lf 1564857) (lf 1564857)) (lf 17114587295) (lf 3309947)) (node (node (lf 33537051025421) (lf 9002641686692668473352) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912724082885) (lf 1125982378402299926) (lf 114912724082885) (lf 114912724082885)) (lf 1126035163149394130) (lf 7822320286348798918672)) (node (node (lf 11879686309) (lf 945830694041829384) (lf 11879686309) (lf 11879686309)) (node (lf 8929206034056162730178) (lf 945846087204519972) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144052860663513274) (lf 9297978754052024352796))) (node (node (node (lf 1155211) (lf 1157533965012746248) (lf 1155211) (lf 1155211)) (node (lf 1531963) (lf 9002704740385986658318) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 1107993268392067122) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 3691241495) (lf 891802896977936420) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 135247849373716) (lf 1613893) (lf 1613893)) (lf 1712289) (lf 927848736091652124)) (node (node (lf 86441664369572614550798350) (lf 74769340989448) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1695823) (lf 9002902903167637831702) (lf 1695823) (lf 1695823)) (lf 139104664330421) (lf 7379454317788934766616)) (node (node (lf 11879702671) (lf 8781559980984648679432) (lf 11879702671) (lf 11879702671)) (node (lf 121510330785989) (lf 8781532974780047196196) (lf 121510330785989) (lf 121510330785989)) (lf 69827243728991) (lf 9371927859933582409756))) (node (node (node (lf 112711552868493) (lf 1125988426924900364) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074909) (lf 1071934784022036494) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 9002902928456405270596) (lf 6241869909) (lf 6241869909)) (lf 3391829)) (node (node (lf 84628054252200188107194376) (lf 134151224066086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117661167575234) (lf 1071965570347876372) (lf 117661167575234) (lf 117661167575234)) (lf 16980517069) (lf 981901280086278228)) (node (node (lf 270353) (lf 6051225685288554807304) (lf 270353) (lf 270353)) (node (lf 131406606491847) (lf 891797393312628762) (lf 131406606491847) (lf 131406606491847)) (lf 1144050661371822294) (lf 6346391615862070296604)) (node (node (lf 11879686289) (lf 738667307118788620) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 9002956954059747770404) (lf 65426780905495) (lf 65426780905495)) (lf 2105599) (lf 8043699237328807100446)))) (node (node (node (node (lf 13221601413) (lf 8043735278220454035508) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675520925860) (lf 1107962482066341900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385241) (lf 1098986069003108390) (lf 5973385241) (lf 5973385241)) (lf 3277083)) (node (node (lf 9346855575561) (lf 725164212468531222) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325111) (lf 9002956941965119864846) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 9002956974950468698186) (lf 6376087583) (lf 6376087583)) (lf 3211639)) (node (node (lf 102815008776339) (lf 1098993768604794962) (lf 102815008776339) (lf 102815008776339)) (node (lf 181425459019851) (lf 8781388851895389683734) (lf 181425459019851) (lf 181425459019851)) (lf 1974385) (lf 9371720687753653223440)) (node (node (lf 11342749833) (lf 74770146443272) (lf 11342749833) (lf 11342749833)) (node (lf 14027399313) (lf 7453376403172240179226) (lf 14027399313) (lf 14027399313)) (lf 1702429936701104186) (lf 6862999529118679597084))) (node (node (node (lf 22541666230281) (lf 9298140911126400680014) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 6051207674188580175886) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 1108000964973576230) (lf 52232909905995) (lf 52232909905995)) (lf 3277107)) (node (node (lf 115459056910483) (lf 891801247240732698) (lf 115459056910483) (lf 115459056910483)) (node (lf 1548465) (lf 945846087204503572) (lf 1548465) (lf 1548465)) (lf 1827037) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 5534662808028219293704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758980293) (lf 945838390623223830) (lf 13758980293) (lf 13758980293)) (lf 68727597867061) (lf 5829873772398985314328)) (node (node (lf 11611185293) (lf 7748515291257270468616) (lf 11611185293) (lf 11611185293)) (node (lf 8929206034056095482002) (lf 1125990074983694372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 8855274910680699322396))) (node (node (node (lf 13624270987) (lf 1107974028146950152) (lf 13624270987) (lf 13624270987)) (node (lf 12685107355) (lf 7305649321597894688782) (lf 12685107355) (lf 12685107355)) (node (lf 122610245001371) (lf 1071965570347876402) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 118209782161559) (lf 1157559255659610148) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747322053) (lf 115454224252948) (lf 117111747322053) (lf 117111747322053)) (lf 958533) (lf 927848736225869854)) (node (node (lf 105014032031887) (lf 909801896485748744) (lf 105014032031887) (lf 105014032031887)) (node (lf 61029271330891) (lf 738675003834531866) (lf 61029271330891) (lf 61029271330891)) (lf 1135041812513849524) (lf 8043591147639215128600)) (node (node (lf 16040452239) (lf 8781596009781667708936) (lf 16040452239) (lf 16040452239)) (node (lf 134705007206597) (lf 7453376408669798318116) (lf 134705007206597) (lf 134705007206597)) (lf 140204578889919) (lf 8043555122140730982430))) (node (node (node (lf 7526974222789667537028) (lf 88520215904270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8389107741) (lf 882783596854001678) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 8781560013969997512772) (lf 6241820749) (lf 6241820749)) (lf 3375457)) (node (node (lf 119309428007049) (lf 115459526115378) (lf 119309428007049) (lf 119309428007049)) (node (lf 114912455614661) (lf 1107996566926999572) (lf 114912455614661) (lf 114912455614661)) (lf 16913400012) (lf 1144034165206794330)) (node (node (lf 1319057) (lf 7305604282303086018568) (lf 1319057) (lf 1319057)) (node (lf 8781650092566125297862) (lf 1098962979258679322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2039929) (lf 7526983236581629083676)) (node (node (lf 168229171806259) (lf 7231862344203410636812) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311441649815) (lf 9224443983734231646244) (lf 119311441649815) (lf 119311441649815)) (lf 3449251) (lf 9371927861033094037534)))) (node (node (node (node (lf 188425) (lf 8043699250522946633782) (lf 188425) (lf 188425)) (node (lf 65424633258007) (lf 7748524300655548481548) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384969) (lf 945864778902454310) (lf 14564384969) (lf 14564384969)) (lf 3359007)) (node (node (lf 82209907429036952849072136) (lf 882794047717539862) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292335) (lf 82466727706644) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 3424633)) (node (node (lf 8043618172539944263826) (lf 1126034058066739316) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 927853687049044106) (lf 82466727837718) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175194321) (lf 9371756716550672252944)) (node (node (lf 12550774923) (lf 945830694041731080) (lf 12550774923) (lf 12550774923)) (node (lf 185823237144659) (lf 9224263834251578359834) (lf 185823237144659) (lf 185823237144659)) (lf 140204713140467) (lf 9297969746852769595420))) (node (node (node (lf 110512261243017) (lf 725157614459142152) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 7305586271203111387150) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 1126030756914511910) (lf 67626072694811) (lf 67626072694811)) (lf 3424565)) (node (node (lf 46732801187861) (lf 1071945232335880218) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515681) (lf 1125990074983677972) (lf 1515681) (lf 1515681)) (lf 1810649) (lf 3359103)) (node (node (lf 990895282853224588) (lf 7231763262812585050120) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13758980237) (lf 7453367393773962166294) (lf 13758980237) (lf 13758980237)) (lf 68727329169461) (lf 7379400274593406222360)) (node (node (lf 1417357) (lf 9224254817156718952456) (lf 1417357) (lf 1417357)) (node (lf 64327135158341) (lf 945846087204618276) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025498824769596) (lf 9371846795140289593372))) (node (node (node (lf 1155085) (lf 725164211797442572) (lf 1155085) (lf 1155085)) (node (lf 16845889723) (lf 9002749776382260445198) (lf 16845889723) (lf 16845889723)) (node (lf 138003407855771) (lf 1098989367538040882) (lf 138003407855771) (lf 138003407855771)) (lf 3342667)) (node (node (lf 819742003801809042) (lf 10804936742) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 954873085387358340) (lf 891820483057057812) (lf 954873085387358340) (lf 954873085387358340)) (lf 16712081577) (lf 1116999922052169780)) (node (node (lf 8191075032088930599054) (lf 675614713446580232) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 131405666967751) (lf 7453223280784909303834) (lf 131405666967751) (lf 131405666967751)) (lf 69826975031351) (lf 7896026202248525037592)) (node (node (lf 7583703085) (lf 9224470989938833129480) (lf 7583703085) (lf 7583703085)) (node (lf 1098997070630109380) (lf 9076689887159191650340) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445881521099734106302) (lf 7527091324072197799966))) (node (node (node (lf 7527046286980976582788) (lf 88521021014036) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16980091067) (lf 7305793436785970806798) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 8781596042767016542276) (lf 8389369885) (lf 8389369885)) (lf 3490145)) (node (node (lf 1269787) (lf 909834887673495620) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 1126034055449444372) (lf 14027399367) (lf 14027399367)) (lf 138554572898476) (lf 6641530507245635469328)) (node (node (lf 99517145063557) (lf 9076491713382424199176) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436465229) (lf 891797393312727066) (lf 5436465229) (lf 5436465229)) (lf 136905775554777) (lf 9150296715071022415900)) (node (node (lf 64324987412517) (lf 9224110704167666089996) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 107756703334438) (lf 118211661586583) (lf 118211661586583)) (lf 3178765) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p24511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c426acc5cb0a29355e18b8d2d87ca0d3c0894d2b887a0bb4177834f07ca343618b8ce90c851ade1e182010c591a861a782ec8d23013400b82c700191a1e00c8cf88d0300640c3467d80a602c4006467b85fa010a33ac63b0cbd15862e585608c8710f41d144b58a3217e425a461f8bd234320d6c5e903590c8e02d83228ba717a430f457b8bd615ea2e8c5e70ba116ee2f385d282df17a42dd40a182de0282077c16d01dd03ae0b680ea81db05b407645bf8bd216fa2dcc5e90b7116f62f485bc8c4b1a04312463b8c8618ea30dc6430c35182e321860a8c07190c30146198cea1862304c6750c1118be348862e8ce31a8433846618d6e198230bc6870c2d12d633e84b48cf319ec25a464b8cf212d2155c64b0555192632482aa99670b1c659414d82d205320a7c169029d052e0b4814a813f05bc04f415182d20542692c0711a5919de2f886769a1f05dc6954479802e349216fc01905bd09c61388478813b05bc04e413588ea04d267fc5ed1a1d33f61638cfc99b30e3c67f45ef802a3362057c177015d02a60bb80a8815b05dc05642dd858e0b72055c177015504ee0b9813a863f0b2c18f416582e205920b0c17102c10ece16683b287630b341d843af859a0eba16dc2c705b50bbe16482ee85db0b2417643b5859a0ed21dbc2cd076d0c6e165831a81fb05d407e40f982ea03e207dc17501f50c76165831c86430b2c19045e58bde17922c5c5f30b15057e0b8815e82c705c40b145e38bde178a2f0c5ef0bc1177e2f785de8bbb17bc2ee45c98be217226a1c04f1a8509d616382748223121c088468380ba338a326c2ab096a1a0c326464f8556193c3264d5582a60242178c2c905e1354e05881531a150bc61b982f085c30b1c18a83a1064a0ee417046a980a61aa26a8c3e91a9f10ec6a6c3171a9733a41d14d498a56351e16684d49a8b0b1c678468f870a12d433e86910d1e343a672c05d034d19762ce8ce50cb9350e0df81a48ad7037c2b580e09a83093c65d4d3f80aa025268bc00f1a2d34f621f83a09a7710fc1d1432388ba0c8a356c6870d5934e605a84629a6f17342ce4d3588820c5a699c59d19b60e8a698c0b102a6039a282c5cd0a091aa60a980948d0b1aa43424d2f869e0c5a413c58f0b2a209a405c8070b22202a2a2c54509a934b6143813e9a5707bc0554d29871e120c26845198bda146233bc54f0916172209fc173027d187e13b85bc8c1b187c3064275802609d223ec41f094a0e24268416b896a19dc0a8413582d609ac0828134826f05bc031847d026d349e0b5827300c204da23cc5e908f214fc2df420383fe080c56a4ca785f6329a692c33900a201da691c6930c0b1a04302409d83c60e1404e483387fe03823f6c2c900260bf416e461d8d0218723dec52309a91e0e1648cf08e1b1c343e787bd020e1e0a386c70d0fda040c4194cdf8a4e327e16484d48fef136c430479385920da41914717859202cc2938c9e8a37337c28d470d820a04043fb40678f261c3403387168f27018c03287929a430b2417d82de9a3f004c0064d1d874a0f6a68dc05d0019346602a800c8c571a443154d1781623456026800c8c1f1a8430741df841a077a323c6470555344e027800c8c231a0430847bf80ae0032360c2f50f7d19de33b861f8d82187a66ec5650d3f18cc34bc6a90d2d18b61cf8cb903e501b6036800c899312d42bd867f0cf509d618482dc83bf17cc2f884c90986154c2ac852707b506b60ef8275035a146c66e862c8bef0aac32385f70d3e15ea2fcc5f90d1d344600a800c9a1f078c1c2851a9a1b09dc23f857b0b7e1a7435ac6b70d69194633a86508c27149c26a45fd8bfa184a685c053024934260a9811c9a0f0ffc0894d05816a014c006479188760e823c6c78d04da09a43c8478d8f1a09d43dd411385920bc2087c113021e003209ec173027904461418173022204f2681c2cd081904860b9827d052e0b1208fc121000e047a680c2c70712127c67e8cf709a20c6421282e099ff0b5c244834c99fb120424182e09107220c44082c48c8b19141554cf7871233dc2684cfb858e0b7a67cc2c705c133de17c837899eb0b2400646838bfa1a0a33fc5f70d3d19be35b866e8bf717ec33f84b48d7f1b0435f48dd97e610f45f5463d8d6e18f2465c10d0d33199c30ac6990c29218e46688cb0589218643188610589236e46d88dd058918fe350863e99e714a426a4cf18a4a1352677c4a308c933b616384d499d70c54674c6590ccd339e30c8ce58cea1aba671c2cb064533862ea857485d70b241754cdf85561a3c348864899bb1adc3464cdb8cce1aae34c86aa99b3013c0db80749967012c6594cd78282043266ac3ff01cd3346668850e8cb31a6432c48d789b6235a669c21d03ed33460ce84f8999f17d42f88cbe999b0b2c00b833905c11a9e2fa85f11985181e3538606999704a40854cc983f23312663c21d07d232ea662c1f519720e82335c6750cd519a63438668998706e427c4cc185f6139265fc33709ed32f616584d499770e8c0fb8cb98cd619d431c4cb7859a32d629684d49967005c0064cb182520312313c6a70c4d32be0ff81f4995b08040fa45ff8d4e17fa31bc6870c6d32ae33a865c9953012c0518092994f17d42f984e4994b04a40354ca3801e3286025800c8ca71aa43294c9f87fe0eda314c6a90c51) (q (ReplayFast.packedGroup 6 0x1c62753c013002e216c00c82bf05720b0c75380b9041a1fe60cd87f89d4f005c00c8ea88e33005c00c8ea70e323aa642d82b305860afc15c886102ea083443381fd0ea51c6642d82bf02ee0ae405c8037041a1c62753c85b057e0ae40ba874f017208343fc4ea5802a07240c34e198902127470c4ea380a6054c6a980b11d43046c243813e9d3f0c0c176454389ce09142a182109d3b011c020841f072e0b1274dc1e703d6139a20ac1e3070a1462208c41509721042375c2cd05921b5e20f840a8cf30e0423b86788d9f1b5c37581030d9d3a66013801d13353a5e2a684e49d2b109420e82ee838f0fec08941c5896e13041bd41c3838e070c10a41c18382071410a4677850a19da749c05706d20c7a748c3b901893a3e1b6831e9d1b0fac1cf4e8b872e02b2744c015067e072403c4e87883e103a742c38d015d3a0e12181809cbf06dc72f4e81837213ea73fc011032e39f60dc81829cf708fc10a4e5f834606947118e5e9cf30a7c14b8ce49cef006402e8e65030e060c0d282791cdd39d600c8cf90642382c212849f09020e241624e739caa1a0c738c2ed0226392e24e8e4a9cd706e427e4e5f802a06dc15d8e5f1cd6061a6c5c43b1b1539b60d281a30306061c73282791cd939ae13c8e6a9cdf17d40d18e6d853239ae0f382149cd3124409f4e67891a04fa732c1870482060a731c0110326060a730c0110326061272fc1b7002a0aec12081869cbb186c32f4e5b89120b1272cc1b5056e0ab472bc1a1034a01540ed4e5580ba0c7a729c43b074539461c3837a8a1712ac2854e4f87d23432726c1a704f6068a725c41f1a0139261ac83169c8f06f408ac259034901ee0df8d4300f609f408a813c9c8b0cd417c82c483db069c0d181ed04f60852721c3a10c17182c3364e4189b6232271fc32500ed38f627c84fb050a38ee24785c89c73008c017899c9c6f107471ac4a5058938ce2ea856e9c63116c1904e2f8536128c08c816091af02bc05481e911ad38b605984010a560eca715c4a7054615b42f04e29866e0c7a713c42f049603f2312c1f1015d03ee21780fa829f102408940998c4a17ec04c814e9c4b116c2968321000e0ed26c9c3491b25388e02781a305320692710c51d0a21375624184890769369628e84fa83bf077c6ea4da383be369209cc1df027134a60ef8da288a3077c2284d0183be34a223ec1df08f933de0ef8d008243077c09044d183be33da162c1df09a108560ef82c48427085415a82129c3f003c0798e16999f06cc0d1481b8cd60e823cfcccf0fe91d6640d875901761e7a3ddc1030f75387619c82749c3708641f286b68faf1f043f7810110491f5610881868edf1dbc3eb81050fa938661d284649c2f028c0214e1584c60692709c019030535560298d549c2310241144ccf906204043e64ca787fe0eda483c04f00f1235e02a81a2909f10f41d048498b9a34ca2fac05d034917ce0288339063d0aee0db80150305077e2fa85f303be329c27283091092213a0efc1df05751a9e0df834c899b098c6a141df8d4e235c0ef8ccf0999235e26b81df91ae333c35381de91af333c48386a711ad23360df804f034500f601e80ae8d0f1ad432545f1864a0ee434344cd89b22332261c05904c6069a160c31908c50aee2f885f509ee1334261834d037e13e20efc2c10576077a6a5c34f062123a621d8d4a909300bc0118848909f23a4010884e9c1f014419f831e8a17142c2f24e0d890211a2705c01905b938261528162807f00fc12380fc9c0f14b422f80b50769381601089749c0702540488e0183d202ba6ffc02d164137f601089b69bf7008401589649bf3266400f8b209bef0d4c1894df58042270a6f9c023133d37c601089aa9bdf008c5b74ded80562cca6f5c02d163d37a600f899a9bcf28e40168a689bcb24ec0118a689bc712ac1bb4de180d6180e301865e9bbf108c07e4ddd96de008c4b84ddb804225da636c02f18d9376610f81f69a0b0b346824dd782c202526eac28103ca0b1245ec02f18d522ee45e88bb0589374e01189989ba3008c4d14dcf804226ea0c4c21d0311373610e81f29b97102c0704dc9877e2b326e3c42901f5371601189a09b8700b45944dc181be108c2054dbf805a2caa6dec021136519fe33f857a9b770e2c1764db9832a36de10481849a1f0e4c6874db5802a32826d9c197060613a26d8c3e505dd36be11480de9b5b0c9467c4dab805a2c2a6d4c3d31b29369e655869a9ae30c246b84da587fe341c177838905de3634180845080ff01fc000807a9b4714b41da83b307e211426d0c35f1af1367e11f858a9b3b0d7c17f82ec845f00bc5ec422d845e0abc1164d9b85f60b726ccc3d319f1365e0cc858a9b2b363c1da4451888a11442684d93802e0b726c8c3d30766363e0018cf89b1b14b41db4d8b862e362667483a09b0f172c2b24d859ae60c4a09cc11d02e604e42684d838c6e07d2686c43d1a19360667483169aff004c0224d7d8042261a6bdc01305fa33ea6bcc2f705d935de17d82da9aeb0bec1764d738cb619a41cf4d71802633ea6b7c02312bd0b9e1a982e69a97352c18a4d6d88620c5a6acc34f1ab135ae0138a56931300844c44d6985f60bba6b3c02313053596210858a9ac700744cc4d618d6a1a326afc24f02350b8621e82e09abb054c0474347868e33e26adc3e907da) (ReplayFast.packedGroup 6 0x47c461820f117222c402f883b097a059c1598175116608a410e80990bca140409a81450e761b2c3d687730836125c28e84d50f56167c25a84730f5d0516159858d057e05c415c82c308ea051424b84370da632d445d4145857e132c2c588c3028e230209ac177099e1314392834d0a3a139417d814481330afc26581431d66162c0b88173023e230c460858d02ee0ae416182b30b6a16c429688bb086610dc04c87210e1e1c04394872b04d60a342ae82550d6e04d43204099907605c40b3817302ea051c39d87ad0f4a1dcc3d1841b09ea0264134878a828f20ec0a381b90fe5051e030817102ce20143e981471001083e0b88173023e22c40a182bf02ee0acc10785b11d6e230c4598229043a1c9c40f87a909ea0184401420f82e205cc08f81431d66230425e82b30342179426c84d7115e22d40dc851d09f2167c67641a18a52135c67688b4828705c40b9811f116205c40b9811f02ee009c43980550ff605c40b9811f00aa06940dc88af118a06844618ebb117e069c0e5820f028622e2107c5050d1232ac15f82b905860acc18b83130876136426d83251176230445a85271b5106860b88173023e068410788b103ae009c439420f82e205cc08f84bd056622fc2f1871d0e6a3b4c0d281b90f8a22e41658ebd02e205cc08f88b5115e132c15f82b9098a0b0c15987bd09aa230429588bb07b222cc10783bf03fe205a3e2c17102e6047c45f84bd0566178c38e87351da606940dc88af099e0c3c1bb82c90f7a1364460473582e205cc08f8d4310be23140bb868311721cd41ac887300aa024239ac17702e61cd441c88290f8a16440308063106e202427a88348e3b12f415985e302e205cc08f88c5057e05dc15c82c30e3a21cc02a880d117210ec45d80910a5612f415f84cf05660ddc1fe8705044e15d2406c17102e6047c02a81a5037222bc0a1cebd02851c7615981a1058602040ed41a182e205cc08f88c5034e00243de81a1037201544398ce511720afc15c82c305661c7421d80d111751c760b88173023e230445782bf02ee0ae4459820f03fe1f7438e8085101920762f087ba8fe7136445747bb8a3a143a326c36d19c512d60f18385096918462e685648af3014419f83208ad308340fe87968557065c0c141498afa139204cc28d0131051e146826b0af2026604c864104a9051601788b68287136c45a41358c3a04d2075c6a50af502760a2838503c61934155812d02621814308809d028603aa0a2c1e30292051c0a282ab0c0a18443f942918dd205c43f28173052a0a4438685691039191e11a81e1006e0aac32386050f7515a626584bd056615a47628d9e8fd314c42bd47bb82520282323c03703c2191c077459382e205cc08381050b261e023dcc17102e61fa408187b88e8b05c40b987ba8e7b05c40b981750e7a040c3a247f3813a04a407547cb8f9604043f947f5820211fc3fa474d82e205cc0ba874d02021d0276ac17102e616542c8879e8fd705c40b9858f0f771eec3f5482782e205cc41387d69da712f4267805500ba0dea768c2fb1a55197612984411a6a173432e4ecf9d2a0b12766cecd15760f045e84ecd877e0f0c5584ecb893a1032764c2431d8f10a407e4ec599e21782761c4a902c13b060f780ae9d7f0f541eb82c49d7b0cdc1904ebb83ae069a75cc2ef0712044a75bc5290b69232e69d843f11953ad6190838719c53ace29285c10b653ac616686129a13000c0008d08895f12bc2f04eaf8022346271bc1d3039e08521a3c017068d043e0df8d43058e0d2400b810f00f937561c3852d1baa14b46c68e3707693ab61e58cfa9d570f041d042df858e0b7a754c43b19b70e8466d859a9d4f38a424f83209c230bec2744883800601da434c24f198920f60bb8173002a01da419c1cb0a091fde15f8171056605d406f8e1101c11e1e12781f48ed30fb465d476787ca03823b2c3eb0eb7086c35b475387d6086c65d474f89ae227a39fc4cb098a0f7416d473182ee05c404847198e322432397c17702e20da4048471988ba22da01ac2f500691c4e0fe81f48e0b05c40ba80b310651be62be855281a314ac26a40cb89b6234a01ac17702e205cc0ba800100061c643fb8015006a1c1437c87130e7e02ec39780cb0eb60474399810301a222d2065c17702e21c4c0ba86f901c21cc406587479132136c44f46478c1e191a39fc7f7002a1c6444482b9057e0b0c159873e806b1fdc00a8719057e0ae416182b3006a222439fc4db110500d63fb87190f0e00040018015001e20f40ba81710e8e05cc39f8035023a1da408180d189b622ba01ac17502e21d1c0b9873f10d21d4c05f87650eb61d9c753874f01a200d44204ea7857e0b0c0cd4753857e0ae40ba87529a3b136c44c484d89b6211241ec84d107a21a400f889e90d305d40b9873f057e05c415c80e10eb61d9405f8753841a1d4a41ec17502e21d1c0b9873f023a1da408188b48f0f1fdc00787190f0e00cc42647878fee005400784db0f0d1fe62be84ea8f0f0afc0b982c3108a00dc3c38845006e0afc16180b90ff20afc15c820c8ff70d3c048475b8996131468e472382ee05d43fd875b006e1c8a3fbc8650e3221a415f82b905860acc010883d00221fda38cc2bf02ee05cc16181750032004c00b883d0e321c1439f80370f0f066c3c347198026005c41e8ea70316))) (q (ReplayFast.packedGroup 6 0x1c440688eb30a6202640b9857b0d4617e467f87e709de13c403f87e10ede0194437404981321cf401b87b9046e106c06885310c3d00de0688eb3013205c40b9803700921cf405081030daa050c386809b0fd602f43f180bb112902f60b8854d0fb202e444a409b82e205cc04c8eb30092028408186d502861c3424a85e702ee1c4423a873d0a62059c2a4854b0fc61f6420b80bb0466026a050c09900921cf4759853102ee05c40b381730d9a1c0c3ba8143092e1c342f380a10a92152c3d9879708de105c11980bd01372254220843f111a0f1c2bc86730cde216c2fe864b013603ba050c17102e61dd414a849702ee1c0c39e81750e8a1fac23985b90d661aec35f85f90ba216ec2ad850119fe1edc26f84dd031a1e12024ceb30a6202640bb817102e605d408281070dfa1b2439b81430e1a165424a828f00921e04136816f0d661aec35f85f90ba216ec2ad850119fe1df426f84dd031a1db2024c17102ea05cc39b85490a961de43b880bd112900de0688eb3013212f40bb817102e60acc050874d006e00ec2f6811f0bc21c34147817d0e16078c67f80490d2a1a3435a813104da099c09787cc82fb17b404c874d0a6205dc0b88167020209ac38a81e319fe1a54346864f0d6a08cc3ee854b041e1fd42df41318a62059c0b9816f0c9e1f34119812f8a961e72024c17102e6026475986d102861c343bd828d0e9a14c40b382511daa094c2a4854b0f8e1e7411980bd0c8a18f4102403781420344759857d006d00ee0b881730f9204043f8403782e205cc04c84bd05661784386874d02ee05d428e84df09ba0124097817d006e00ec399412f82e205cc3c481010fa102860688eb3013205c40b986e902861c34050882d0afa0682050c1710fca05cc04c80d11d661ba40a1870d0936179c14881770e5a05d43b187b502ce078c1c28cff0d261a54302812f0ffa138c41180390832028409885fa825f00dc11a80a1025e193a0d0c1770e5a05d43b1851d09be13743fe818d809200dc0bec85910ae17344294143897a0acc09bc7bd0bc1047e2be80d1857e0ae426282c30566047c2e480d109b204dc10785330a7a051c0a188db02fa085c409417d8132094c464414781320684417414381a20ae4262811f0b9204dc107853b0a7a17a426c809902ee05c40b3817302ea051c38681430f6a1d8c3968291102609dc0c687fd09c6065c0be8823007221620c6c1e1006e08d4324862b031905f60bb872d02e61ed410784e309be05f4411882d10160e0c03081ac828705c40b98099023e04dc06882b9098a1724107853b028e1c3476a8142828f0afc265858b098a159c26a8ced059a0f643774143857e132c2c5855b0572131408f85c9026e083c2f480d109ae026425e817102e60acc48481430032178c0a3870c841f02640b881730f3d051e14780990e9a05dc0b8816704da051c08087f50ba61c5435986bb0d7e17e42e88cff096212cc3f8864709be1f420a3c09902ee05c40b9870b0ef6126c2e886c30d8a1ad42fc85bd19fe11ec3e487d709be13cc0c1413781a2136415c84c5023e172404c84cb097a0afc0b8817305860acc09b8593020a041c46d878104da11cc29985bd0efe1acc2c586bf0ab6050c2f1870d092a0a3c2e8413781a2135c26c82b9098a047c2e4809909960afc16182b30e8a14cc3dc858b026e236c4848019028e137c26e818309e6382a0a3c2b9098a172466141438a3a330a09bc099097a0afc0b8817305720b0c15984410fd61c342f185670a3a13e427b813711a20cdc4314137899e131426a81c919da0b2c1a640d1823e247c15c84c50b92026425e817102e60acc47c8253026e140428e8143088210fc3f58915122e1c342f082cb01a1050e0bb81730f6a1cb4418882d04ee11fc2df81e3070a358428c4137923e026447c8253057213142e484bd02ee05c40b982b302ea178c48d870d0b9a1fac48e86e90f6a1d8c396883109aa09dc23f85bf0a561aec35e85f90c3a33fc41681431a4e04dc40384f3104d050e26582bf0572131405d80b904220f74408411f996e050c10788d50286136c482811f057e132c2c581470a3a139418482fb10aa008c48741478286245c08f891d0132246c0a389151da2243c12ac3531c9d051e19b814705f61cfa107c143023e0afc265858b041e1474273819710aa0084477420f8372083a0a1c2bf0996047c2c582b90422050a107c2c30566395a0a1c09902e205cc0a1820f020a041c3b885390efd083e0b88173034214e43ee81010f3906860b881730f95050e04c8143105e14e4409414382e205cc3dc85390fb2040c3cb411f9d6e1754294809902e205cc26781431236135416582c91bc6245408f890e828f12f426781468287135c0a141479d7a0cdc02b837d0635050e75b85d50a5202640b88173099e33b426a890305960b2447f8de311f6047e1a986ce8133050c759817102e6047c04c885f118205dc0a381a100fd051e0b88173023e050c759809910be23041a48146834307243f9414789ae22d20a2c5b30b6214a42854099813205c40b9811f1162050c75988c109ae22d419b82750042210a04cc17102e6047c45c809902e205cc08f81431d6623041928329116a136445781b90032060c705813589c213ea04cc17102e6047c0a18eb31182068415f84cb02863acc2c5817102e6) (q (ReplayFast.packedGroup 6 0x8040f94117822e18721a1c343069519be07480c28cbf0ff4089464f86e20d84162464988c215e2323c4a90121190e21e866d0cbe355c3214645887a190618b8ce91d5518f606180cd03e518c623083208bf3001c2fc462f814601da08bc11f03ae0dcc08b8d3e8c570c0c69546258cd61a6a236cce308da0c822fcc1070bf1187e1b481071ce518760038373023e0bc40eb809505363b0a305ce2f1a7d181610f86108bfb0c041fa82ee8bf33a4c1b482ed040a044a2fbc3c3074117b659c80b318c517a659a80b11701179e59880b116f9174e2e980b501662c022e9cb6101622c522e8c0b116c916f658780b116b516ee58980b116bd16e605a80b1168116d654e80b3159116a65c680b31605167e00381a71a7e093c66b42e585ca190a2caca9b01662ada2c9c1d71199162e21e8ceb0af70efc4274567849e047a2aec5d50b69153e3038cb08a97181c318413b827609f4143c287034914ee1e18e8c8a730f0c65845338c3218e228dc46119c514660178df28937008c24d450b805200bc53344c984a6232a03ac0a300e912d654d80b1154912ce2188cba896312c45ac412f87f204ba258c0b1161912be58b80b116c5126e0168960892f182c06244958402030a23fc63b0d6111ee25b84c106ed11d6152816088e710741ed413d896e12fc206407980ea01e4248813c86970d2c1624471893e3832237c3ff05dd08ce0288233058a0d6c18f446d86ca08ca235c0030606011a21cc17302ee01d221ac31f093e119a20cc28104f217d220bccb9073d0446088807c87e70a9c2b84333852e0852119c3330465071e1b281c687c709f409e43e199c63ad471a43df896e12e41f143d98baa16b21e4c1e901590f1e1f8830105dd0456027811487070a9c2f143818b9615c219ec43d06290cae1b38ce31ce20c7a191c2210c210aa618083f705dd0a460f281da851f12042448320851b07fc6e6427387e60eca137c45b1c623754671426d809e04c408a8e7b025d09ae18182ee84d31024177426787c212fc1ef425183ee167410c85cb0ae904560dd8114846b094c21f8cba84670cf4162421788ce00da107c253087e3312102ce4b19c5078625c846683bb06c40e881a28273013409c41ad80ba39ba03dc04f00f506ae17b8e44834339d418f4099870e0262032c52700c9063619b8ea6821f014c087417d9d82235a0b7c00f1c2d059e0148e98828f0c1c75641438166329a099c0511d1104c62948ce0825f14a4719412b859a0c8a01dc29d0075047e02a8eba820f015c3974105855212ba07dc3990c4903be02c8e1481a3092c07d403f885a00fa05ec48d1a49028602e8320813b1474273409b8416060204cc38905b901961e983b3000633ea031c46d096e11aa024c4850b9100ee2d484a10bc500de04c817702e2059c0b9817501a214c475980370092051c2f5806500761ba43f287630e5a050c20d870d0936018c139826f026604ac13b8807102620c42a784f51056209416986790ce20f22031c04902e200ec3f281730132034475986e902861c3414a8037028e05d43b18237083605dc39685eb0a62059c031880703ba17da031c0490076059c04c81710fca05dc396806502ea1d8c01b81470bd608dc0b980d11d661ba40a1870d052a106c04e882d093614c427884f3041e209423f85bf07021a1a01dc065006e01240a380d10a6202643a6841b046e00ec30f820e807702640248167006e051c032826b0e9a08dc0bb817102021c540b980d11d661b640a1870d051e026c01d85eb09de13c43f7876f00c60774324862f0355026e2f581e3070a146a032c0370092051c2f580d11d6614c404c817702e2059c0b981750da21ed438587410ef6106c11b81430e1a126c032826904da099c3c787cd0f3a13d42a787c10f8e19fc33c4065813605c40b980490ef602640688eb30da2050c386849b0f6a0a3401b814702ea1d0411b841b02ee1c2c2f5853102ce02840ee81e300ca1e3c01d820f09e605bc3e086b5070211ec32540a18bd6059c2fb409b82e205cc04c80d11d66012436881430e1a1ed43bd828d006e051c0ba8741046e106c2f5853102ce094476a85f700cb05cc0bb870b0f6a02640ee81e30f1e13c401d404981a23acc04c84bd02e205cc1598049020a041c36480650b2a04dc386406581320124082817102ea05cc0838737006e1dfc11b841b0bd605dc37e80d11d6614c425e8167056601943bb838108e215ec35186a50bf217ec67f84950efa1c3428e85e280cb05c40ba81730e6e1dfc11b841b0a6215ec0b9817702e21bf434e86a30d6a17e4050878109de33fc3be4049806e0344298809902ee05cc39e87b9083608dc024870300ca026c3d8857b0d3a1a8c35a85f919fe1edc2778745014311cc2dc409b82e205cc3ba849702ee1c0c39e8237083617ac0b3838108e21322032c17102e601243ba849702ee1c0c04c873d006e1ee411b841b0bd603442988167086a01943d883810991019604c843502e205cc0248775092e05dc381873d006e1ee420d85eb01a214c40b380650d3a1a9435a85fb070a1edc27784f30e8a1e342df406581321cf401b87b9046e106c3f480d08093026439e80370f7208dc20d85eb02ee05c40b3810308ea1c44024874500ca110421c809b0fc213bc34787e681370e04031864b0cc20caa032c17102ee) (ReplayFast.packedGroup 6 0x135c26d8bc28f5710f418b41118af20cfc0e481111d491e9625385dc8f3f0884312478f804a294a386c43b1d551b660138a528d87009c010893c8c5300844d6457b89b62aba069c0d3005618a2069c4db01a5036e28e84e881a715ec06986290016036c361824d0ba61af45f6861f17c6135c5f78cf117e6094c2e6844119a61b2e23f859c8d8718a42bd80d30016045c26a86bd0f16151a35ec02714b518a626d80d3031117e62e0870c8ba30074536459f867e13f2169c1bf1a8615e419f85a509f909363c78546831323b43968bae81b72fc448c872c81a71e9401584db05a60f043d2879f0af6002c00385f9043a135c2e880ff016e1e1401386c30c3e1eac21e86451d560d3c33286670cda044c31486970c2a18ec1f280d301b2036c2cf8dcd19a6158c04881cb03f2093c2bb8177031206940c5824d037a38da2e8c4d70016174467886cb0db212bc3dc85bb0c3e1af23dcc21d0876189475583e50cce044c32c8d2e8db3045c35ec0270d791b0e5318cf114bd17e61e0800b0db2135c5fc8cf117fa094c21f8d3d19b6199c2db8615004e332c53089fd0c3e06fc5f484fd096b0c943b142d389b61e943cf857b00562af41698ab50bf2009c51342d3843a12d4005843d09ae2aec6788abf04a6334c361863905a6206a3d2c79f0af61e943dc84db07822ed410f83ed073e1adc3328bb30d2e1acc5db86111762045c0128a508f73136c3d2879f16161ea405883c10016135c5d98cf1176e094c21f8d3d0cce185432c8ccb13e606fc6a18e2304ca171c27e8325067e0c545d647b7846a009453a47b589ae2eca386c5570aa60a3c38647b3837e0cfc27d47b1843e0fb411a47af8b8e15623d6c21f07da18b23d5cbeb0d662f9a3d4cb0b01622d5a3d2c79f09b62ab234cc69919951a4e2e086931d651e8e2e085568f3f15ec3cec547197a1e2c3c7c61f000e1cb40dc82b30586076c0d1478d8162002c39681b90a960acc15c85f519e209923c5c00706560d9c15982b9097a132c0898ce30372103c2fa80b10b560992179c02514e50b561cf843107ca0c84177832505e60b52312c43b0c2218941d147898b4613f22a3c2cf0016000c003872d0372151c2a5478584a634f465c8cd28f0300844e94777804225e227fc4e109fd1d165b880b1164918f6442872c8a8f135426284cf030e10e41a6854709f911ae010895681a30344135819701a611aa2fec2b3057209940d2457b8c7a15ec06380b700161ddc3de84db09ae23542fe87448e7b007c4238027107d18f639e863d0af6136c0158bae8ddf148c377473d8c7a1cf22a5c0030a951cf62bd80c7003e00ac068899e8c7b15ec3bb863d09b600ac5d6470f89ae2f9a31ec4db0e1e1ddc39e83c10af618f474f834f1b161cde0158bb68c7b17f439e83c10af60b3c39b899508763aac26b86630cda2644303863b0a461bbc0fc863c8eff135c538477d89ae297a3bbc57b0e6e031c068802b108e1cb23bac02b134d152e39681b905720afc3ea40c38a96030a3b9c4d913b11dc626d8be28edf136c5d7476d8c761d323b1c43d1b120cf23a6c1f7019e04323a2c0070e7e0bb40898ce3063e100c680473f86b60d94162833b08960c8239ec7370af6136c063802b155a03444a74737803e15ee26d857a8e570c942db84fc8c8307f41e0820e8af7002c2bd84d50a46135c48b872d17dd15ee395814f069e15ec00584d50a52148c32085f90e6e1cf4129843f09ae1cfc1e08eab041e199c0fc8615004e332c52f8ea513d91cfe0138a328e7b135c0138a988e6f17e405884d7004e293a320c6410e6e094c21f873d07823aac107866703f2080430a8659199634d45118ea517cd1cf626b8abb11221cb239bc7370c8a135c64d473789ae2bfa320c0b10e7a1cfc32087368e7f02c425a887f0e591cf626b8ba48e7700844ea473789ae2e8a39ac02113011cb60018007037239b2395c00b09aa148c05b872b09ae2c62395c003000e06e40d281871cca095c108457b80161c3c395872d0af61ef426b8c348af709a40a7855b001615ec1b484d50a461cbc1e0873504a610fc69e820f0cce07e410086150d9a332c7528a0a8e6b29d41818733803a269a397c4d7159915ee1a7800b09aa148c2bd472d8e5602c400587bd09ae2dda320c43b0c811cae00587bd0e53135c59542178566131415c8265042d1c9e0dc81868e4b0cec22580a08e4310f4618457b8af60f043228c31185a1c76100820e8af72b445638acd087e0c5c674857a8e2b16dc27c47119c7a061a387c00b19e51c3621383da8e070fdc1754701894e178a37ec21b043e30da377c57d0d8a154c24583da8dd30c042c284e48db32d9c0588b1a8dab211c72f89268da700744af46d187da105c6ec46cf84ca00da366cbb50a462eca365cb1d01622da2364c5230d8b15f42aa4205820e0da41028e928d8707dc65d863907ca32ac6a581128d7f15f42b746bd946e02c452340d1832e0c0c068846a8d77110418a46b3801633c2068c0d109d51a961b98e9e8d470f94308469d86d23a7a34ac01f00562672349c5ad0d1f0a742f241b79cbe06dc21c46718416061a08bc671022d1a362db81f90aad1a1e2bb85528cff2a840598aec8cf319e405880b3173119e658280b5169919ce1008bdc8ba3174458c467186e6075c17880d91a7d187613c82108697)))) (q (q (ReplayFast.packedGroup 6 0x1f9e29383b48fcb14743eec4fb09ee0a2424585c88fb3149c1e983b28fab120420e849d05891efe3df8cfa8b130ca418a442f8b1210bc07180e1054208a211fc239047e154a3e5c27904191efe67c8e4b07691ede12284ea8f6333ec16e841d1cb51e3e17f8dbb09c91dd619c82dc88db07942364233809a08ca39fc05b0e7d16e61658cb4840b015c10245a98b7216a20eec04f03b919ee009867a8edb149c6c8463180b618c228dc05b0a351cde02c87ca88db049415281da846708cc22b846c846711b422582328da30b2c68d46c58592328234ec2cb19e516660e88214870317042d642f386ce044a173c02d07020b9c2cc82c919e20bcc015801f1a561b1418189a685e70bcc0158c2f0f6230c22ccc2e70702135c3f383ed043e00ac11a8c270b8214943df86d085cf0e0417387830fba15f426d801f0e6e1dd40cb830309d511fe16487bc85cf0e0417984db05ce1f5400f802b1336065c67980051cf90b9e2cc878f05ce32321c0c2f309ae0e043ec42f3805a1db423f82cb09ae1a743f2861f19e200ac17983ed043e1eda3f2c02b1bd11f7621f82e68edb0b2c26b87bd0d3b1f6430f802b004a29c223fc2cb00ba11fc08b84ef8022003223fc69d09ae136c23f82cb01fe031c1cd8cf10eda3a7c135830306ca103c25f84cb0dd2161474a846709d602840cc84ef09e6156420c81ac8d3b135c34e47d580562eaa34ec03105961ef406387dd004a1a723e6c2cb0f791f160278e5e8f7f0ee43f2469d8056268c34e8a70870300ac1c08c2c8edb031c3ea8be08d8b10f412986430c361db21c0c02b003e18ac4d142e787020ee41734599887a16641dc802b184e0b9e12982e68b330e043e6454f832e00440c2454b80aa069223fc02b17650e062be852304a610fc69e820f0cce19b40fc86ab0c761be40fb85b704320e042cc42e78a461b143f081f90b6e07d423f859a85270b2c3df412d86d2044a08bc4db0a9e045c149812d00161f04678854a85a30d4c17382d106251ee62e084fc8c4333c45bb45cf969e02c45cd454f822e0a4c31041b78a3a139208bc11707821f1208bc7b9022e153c0db87f50ec600bc01183290b9d1fd60178c028f8b1f1408b41118006001c08845bf81f6024a2a7c117005e04b43dc81170f8a0f0426b81b7000e0e6c16785bf1812302c2fc83e903f20e7c01186630a9e173a3e2c1b70f89045e08b81b7025a002c26b8cf118b11f8e0178b0a8f7304b40db86b30f711f460df84fc8f1713645a7472f89b62eea0dbc4d70fa204b40db8179005e1acc3f147278372099e2e084f8836f04b43e881790e5e0f0408b8003000e06dc3c582670c121c9c0fc8cb110d61cb22fcc5250bf11fbe1048e6084cf18e40bc879f043a0d2c35982668f17002c679878a8fa3045c09684db09ae1f44017812d09b6135c3f747f199e22eca3f7c6b317651fae26d8baa8fa31acc5ee472f825a002c678872f005e1f423d1c5250f451b466128c2307da087c36885250b820e7c12786650b5e1a5c6c347e9837203ba3f3c02b18491f962ab855103f215dc0f9869f0ac51f4e5cf80b116a11f360158c26882f0fa420b8cd28d6b2d740588b10825b04b435a47c1805e1ea2096c4db052604b401787c1016217f43d446b5852604b4310c11709b6188231eca3f01622932310c7d301622c44450872c8b9f265c3ce8a008b7f002c264c7bd18110a4e01684db022e00ac3cf42678a962f72096c4db04ce00bc09680ff0bfa2eda133c12d01fe045c26d85fd17c104b626d812d04ce03fc2fe81fb805e2e9a0a8c3e9109104b626d87e90c7a094c21f8eab0cda18ec0fb86670d561674149861504ce00a41e08cdb041e07ec3f487e50f9a14c407f87e70fd60fa42e78253087e13240858151025a188435a85be8fd717f45da463d8c7a2ab23f4c02f04cd1be629186f88fcf002c3de47e589b6099c26b802f0fc723bc3968bb28f9b03fc1cd87cc8b3f06fc2cf41e1897e0782346c3b90d191f86291857d0aa11f765a787d98056308a3ebc3b90a461a3631b86ad03ea1a342cd474d8c6e1d32133c2670fa3045c26d87d08fab2f7c6ad821f04691da610f87688f1b16dc7544267878203fc08b800b073617f43c6806304ce1ef426d8bbb0f161e145d54267878210fc1cd82cf04ce084c40b87d50ce62eea3eac641040631623c6c0ff0bfa10fc75586670d56045c00584db09ae1e345ee87d50f7a1e2a2fec0070e5a06e42fe47d597762f6c1298d368f1b10fc75586670c2a03fc1cd80b7022e14743c687b317761f541298cca8fab284432089f88fa722dc3968b5c8fa3222c3968ab28f8b00bc56047c191361cb4585479f91ca1cb45d5478b92221e2a3cec19705751e3e21f843d19191e2e3968bde8bd310fc64641178736045a2bdc5c109ed12c61f6879e8647136c126c4d716c9045e3e280d30af609343ce87c10782136c5e28bc707da0e7c33286970f1e045c5d38323178109362bd80d3049a03fc05b84b10bd2187c26d8a53004e2e9a2f4c4b10bd1191626d8ba68bd317a426d8bbc8bd3191426d834f174e3a7c2a3c021130912c63c68546849b002c26a87c501a61f442f484db09621e2c12647c1801633c43e047d181a60c3c2a384db096115ee06988870e5a15ea3e6c0c7016d1f2e0de87c984ae06923e2c00b0f7a034c3e0c54b0f73) (q (ReplayFast.packedGroup 6 0x3b4306814a829b106c11b839f0742124c0a686230c1e00cc07647318a5215ca385c4d91131119601a802108c9067e3838035033d1c163828035033e1c14383c02b006a00bc4504705859233cc16484cb00d609ac01a84bd196a103a035c06b004200d400f889a8adb0b2c2b640398596002c1668073007115b625e817702e2133c383809088cb00ac420406b806a21040158846807312f426282cb059a119201ac0390ada212c01a802311e500d601c856d109601ac01a456d806a017416580390e0a23c42b6800d00223902382c03902ee05d433d830d861a23ca2b6c039016615ae08b88f6880305dc0b9800f00ed00d601c856b10ce013c20088f3006a06fc21c403590ce003c00b884b006a23c2200c0390ada21dc2b58867009e0b24382800d001e1002382c0390e0a23dc2b6887702ee05d408b88f10cf610022b6c0390ad6219c02784bd02ee05c4262808f0e621c143fb8003016210e4232856c8ad700e447a84bd02ee05c40b984c502ea15ac05880b3110e22cc47b8465025210f408b870b0ef61d0447880330106212c43b867b0e6115ae01c856b11bd1ce61ac87aa8e6312f40bb8171099e01543988707811e075c1bb456b80721fdc01788f2896705c40b9856a88030074425406b820e01aa01ac4cb099e0b8c01a430d805e237a01ac30d00690b660fe8cb0820705c40b98059023900e601c80b302e205d4081840101c10b0e19b82dc820700e405982bf02e20acc0ba8dae80c30b641da403980721bfc0818061001602c4042ccf3042d01860428061007200bc4424085810a00e401788ee820700e41718102810b00e417182c3016212cc1618039010a1bfe01788ec810b05c40ba80b101be03841f282190a46021400484d48587085c01c82e30d660b0c259456d833a00da161c17102ea085c35980df01c215b429284bd098a32f423283808207132c25e82bf02e20acc0ba840b0452039201cc103016200e43598216820705c40ba80df05860b2c08180390e0e05c40ba821901c20f940428cf1042d12ce26584bd02e205d46e542c38966086416144b382e205d406f42c38fee040c383817102ea1d9c48584bd098a021445b8465087a350401b41038fee00e426584bd02e205d400480e10f7a102a042c17102e6046c08e824f096500e626584c507ba00e44458891010a040c26b8888810b224426c8880807300e40588707010a1fdc4874085816201860b8817501be386c070403985720afc10884c509960f743838039118208041e187f302ee1c6c0b9879b0bde217c03081b90ffd00e6383817702e600e40fe820111aa243c04281290bde21b2042c20103fa235426284cb07ba05dc0b8817305860acc37f87090ef21ce4218843d122a041c341887b06ce02140ed87948e7305cc0b8877902ee1c2425e84c50f8e1194083808310f51bfe26284cb07ba0f04482810385f60b7a01cc2b9057e084426284cb07ba05dc0b98175106e0f041e18905121e19ec42a81030e721bfc01c82fb0f31040e25e817702e205cc2628175017604a43a1886d020611e42328756906f05c40b9879b0fb6040c0808cc48e0f1c1c486483580b2085a391c4d7122d085e25e82168e0f1fdc069890111da05d40bb867b00422142353c2fb04d1180625e817102e61314004800b059a118c08e456b80a6047217ac3eb07de24620cfc8e5005a226a095c3091b25032e0bb8173000e220a043c00509a901ce25e817102e6131408e811b04c6118a035c01d10ed010e0dc819f00d6045c02180b30195010e02182cf09960afc26782c30566066c11384db108a22644648073118e086c083830d119e0bd439140738d4e2112021c00302ee05d402184db118e0c0c043406b833e01740dc806b006e06740bb8171011e136c463802710e901ae26d8601037201cc0cf805d06321cc443a88c7086206a419282bf02e205cc15c82c3056605d474f88cf0da2003c440886100d622bc095811b0056234c12788c91132331c2b588d88c0332f40cf4087805e233a035c17702e604a403586010c2e042404180870e0d01ce0cf81b900e60c6442684db00ba05dc0b8801d012221d2353c01d10e9067e16784cf098a1a9a039c037033e20d403982cb00190f6629483d8906b06e4167801b0da120c63358cab1aae0e8a417c48907b920b6252840e87c712341f1482b88520392414ca6b14de0d4c534415f8542038c0af416181c60582413c387091f0d3424784f88bd3209c5cb85e91911209e4138c9308822e62413c43d08762e7a412c05100191ae61c8834c8c7f00440c1439387260d32103c6b90c7e081a1ccc29f052e069a055c3990155208e0d7818f03050a0e1418e6687a30f443f3433384720cca061c3c30402030c1a5481f8786390c658481b8b823acc2d784a10902119238ec3c30e39205e24084a1058916660ea85989027204c40b843d087e31f240bcc85088231d2409cb95171a10ec5c5480d90162da45b0843b16bd202e46e8441087e2f8a404cecf06f9201e00c81848e431c8461c8b73088230a2390c721087e10ec5b847218e422dea402c483063211a2401c05d03452006241846883e307c403147fd8cae1a14282428780b20a1c08d47fb8ff6304c60b83c315851fee3fd8dc915911fee1e283c118691fd6208840f083e0bb20f8c46709063952055c1f10155) (ReplayFast.packedGroup 6 0xd0e0198342875700cc39f434b80661cb2195c0330f890c46019864e84df00cc137426d806609b2186c03306550bf60198ebe838300cc0e041c38066070a17ac0331d390b160198e36857f00cc72542b9806637520f6c03303d906b601981ac856700cc73b41ab806606aa155c0331ce5068601981a083bf00cc0ef42938066368a145c0331a5108ae0198450842f00cc23e4215806633da0cfc03309a105de01982c482eb00cc10a4171865e05c40b9c001063d05c617b832f05b90536019805705d61f54671414b866e35da083c0570c99040e00c81831c1613cc274410180ae0632076c67709fd033e02981591c0503360078d148197054c69880bb81c2021611e80fc80d70bf42374033806605dc0ba806b0cf6067a03bc3371c52000416e407380260a4a033c52d075d01861638cf280870d4c69a403988760c5201bc00300c100d61fe8d688067021401a84bd008600dc03b84cb0072103407f80ed00660afc0b984c5056605d408b806700e6223c1ed80cb04560bd448c821f0f4e1d7c05d88208197010c01b80ed022e01dc16587bd0e45021601c8043006e01dc1868101006605c40b98043006e016c08d824f023a10c403b80ed099613141ed80cd005a222a01cc0850086041c01c817102e600dc02d811d06323a7c0654085808600dc03b80ed01a6019a01bc043059600e415c82b3033e033c26a80850a5a099401b8319075a0baa042c0cf033e00d426584bd010a103c17740cf8086067c08383030195021602182cb09aa14ac0424043808601aa065c73d0065010e01c80ed098a133c1a6804f008500e6382803881930044155407f80ae3a3a039c90d00ee22da01cc17102e601cc07f805901da00e412780370236032c05a811700ce034c37f8718807301cc03f803900ee00cc01588ea807301cc02c80ed00fe032401c843100660404067802b11bd033e0198769099613141ed80cd11261ef426b8890819b00cc0b881751d560f04336863b03ee0334067874a820300cc01588ec819301640b881730142047405a8117122501fe064803300fe00ac432407f82ee05cc03f40c981da0ca401a82bf0566089c019817102ea032406680cf0e910326019817102ea1f7c064875c81db00cc01588e0819712f40b88173098a00dc69c811a80e700cc25e82b9098a0acc132803708d201cc0128879020e1c1c470407385660ae413284bd098a00dc234821700e602e62938cbc80e700cc26b802b11dd019e2b588f0806700d443e80b9064a019c065885d0006001c01988a9057e05cc15c82b3113a01cc44b80b70252366444f8329114638c445682650bfa094c2b4889880e700d403380b5114a045c44f803502ee05d444d84650cf61c1a033c03500ce01cc0a54067806a019c45180b9064a05dc0b9889f0652217403fc1bf00fd01ce3828055006a00cc45482c700e6019e65e8067006a0b2c01988a90a4e149441a800d00260402033c035006622a40338cbd0a4e149441a4067806a040c42e80b9113e0c94076814d10e20db40338cbc829b00d40a680b9064a00d4081885d113e03b4165836709aa019e01a88a7017200cc45484bd02ee05cc15985230a4a22ac2f288ad0b9a019c0dc8d1c820702e4192803502ee05cc028883d08f21d1a03bc0b500ed02e601a834b006a02e445181070515010e0078043080101ce26a852700e6085a05cc035017221c41d580550e0a22b40818033115205dc0b88091011e0d3c0e581d70622229c32b86850a0a1ef445543ab80aa0b242b640b985660ae438280b9061e12f426284690d9d02e601a830f0c020eac05a88a5022e02e21d5c03500b200cc454830f0c2601ca081c0350862110421d8897114a02d4081434b90e2009c44d428b8e0e226a080c465113503b601a8329063e228a05cc101113d00ce0198531057e0ae4108407782e205cc2494033806a00cc3a74043808610e2019c03502ee05cc08088710066217400b804b069201da019c035020221c401980ed114a12f4262828b017200dc1d5834b0e0a11a21a5c17102e6183205cc035020221c407680b911490a2e1a5803510fa040443880ed114a0a2c44b8129017200d40b980370f2e116c44e825311590a2e05a845d096500ce01a8033029721c4080c03502ee05d400e828a806700cc01a80ed114a21f4298817102e605d444e82010172052c05d874302021d420a5c035097a05cc15c84c5056605d43cb8705023e22b42e485e30eb216443d040b9806a17bc00c870a806700d407688a510fa05d40a580b910e20d2c3aa860f0bde00cc00988408c1f05c43ed81730f3600d440881018202225c05a860d80a6046a2f7c2b9056634143828264869700d443e8201113902e601a887d069602e40ba81770cf621040a5809710ba005c690434b806a05dc0b9847906962172249c45d00b604721a5c03502ea05dc43e814b012e0a2e420867b029b00a445040ed806a21f429884cb098a0e6c1e183dd01da052c0a68d71108102e601a88a1010212f40b984cf02ea228c1bc83550ed61f0c05c8814829b00d40bb8173012e217426c85ef1131052e0bb817302ea1c6c38480b90df503b601a889d006a1c2c01a887d0786131429884cb07360f740ba82010eaa20dc0bb871b02e21f6c40382df09c6206420d823704020f0c0a6866d0c760d2c0fa80330516))) (q (q (ReplayFast.packedGroup 6 0xb0616082068d7f148c35f44b3816212ca3f3c49f10091f860088822852702cc14947df86e60bb2103c483040d15462be85230aa20a1436444a78ae6129c2b847db8162038209acd930692072409a82ba8fab0d2c00640ed9c26006467c80ed1c151f2e00886d08f8f000c21c47598eb210023e2c00703ae02523e1c39701511efe0f48e2303b511962e084648a1b1294253850c8f6300bc52847a789b2251a3d1c4d919151e8626c8c2c8f3700bc5d944a181220dd425043f587ea05da17ac19905e91e6653384db14a1080e3398c5904062eea3cbcbd909b631aa2c8c5910f2e30941f58c368f2f0fb41f78c1e8f2b2d4c10e8b368f270ee412246738ce607f40ff8af08ce719cc559469389b23022347cb3109b62c322edc4db183112861b1817688cb0a9c14c85ae8723129c3474245848a33c21a6c5b3094216ba140c4bf098e0d32122c5250b821e8c2a882450722002414081b302ea097c2d781a7054e077a1c8c7b90b8213e41c885250aa211943f0851d0b0a1a4c241817688cb33c400285c109f214942a887a3048a137c290818308ca12843e585ae88cb0e0475985db08c91dee26d8b3c8ef32c5426d8b408893127c224835b02ed1dd63a5875788a605da376c00f0d891a663658dd88ca7116c18d42c3866e0b0c2128cf88a9b10fc34c8d3c85a3187c02e81711d7a0634714814b06ce12041d7411180a20054088800c844f089c1638b2105922c8c26d8b0b0a9e35ba113c2c716421ca41668b27058e2c841648b2305962c943ba8b0b153a0f041138b2d0b22104439f86ed0cca199c2a686530cb21de41688b28844f1dd45858a9d059a2c9c1638b21078208241648b2305962c94269857d0ef22ca41a98d8b165e1d5c113477985922c8c04e81971add1dd6163873189b62c82374c4db1615175e12f8174844f15f435f87310bae089a081c1970612040a2c0c2fb09ca1ba42c0864e8b57041c2d5811e88730bec21c447589b627d2049c09108ea024a3b5c007000200ca05ec2cd00b202f4006476796322c341008a9a8ebf039407180b102c50b0625c84bf0581131626281808ebb31c40178c188adb107c2b647598976131c20647578822148c2e08551083a3b2c20684a707011d561978176870314941c0412d881214ac0968e2c8ea30f4c3f3417186b605c2080c10100ae0bf41ae8e288e9f15cc2b8829d0e011d3602b826e8e970edc1da874987f60f3c0bb45a5862e196c30b874c8b33149c2d285988e8f0e241cb809088730bbc21c82ec85e70bbc41682ec825b3ae468380b308e2050c179812d038e110c1d7436f802e1dd201bc3d30a4e0b6c01b8cfa827f106c6a9827d027d0d7e1b7835e8e8712240bb474186d235d2045c38d01151cfe1f4839e8e7b0f94135472d89ae256a391c19103051c6e26b8a448947128c38d846700c6015c0468483063d1c6e2518e08828305041f280e68a7f015c3c94333876e09e61d981131d72127c2408e9502ed09c613c8332840f127c1c38176817f14fc13880bf040d07b60f382bd056207b204cc01304d635c43f68e9f083a1224252809902ed12d61dc84b48e3310141b282ea8d43199c32c86a1062d0f26092811d04fa39a2045c08b07911c2e2bc8e0f093e0cfc00b82c3013233e42128cfd02ed0d9e1b382aa8e1308e467285f51cf2077a16fc0471b8e0b7a383c0590e0b06e473e81a50346061c73281e70c1d1bfe02e826e82cb04740b28122817b0164703845f01de098c05e81228df7098c08f46f183d23a2a123c247033519ee17d8d751ad20aa4252835b05fa05dc19a82da8bc3127c1bd447b84ca0a640d14379854e17821a3c3cf05b619ec26084b705d20d1c67c8d950002004c296852b064211ec1bc81d709820ba425b847b06f21bc407d80af0a1e0ac42f046f1811e04143dd46df89b2316236dc02113811b3e01089ca8cf7363c1d8431d863a19de0008cf88c9f330470882491aca35a2326c41f02ed105613f8174873b19ac1ce409f882a348c04f4537801612b425280e08a6b14d436d85370de114d629f85350dbd04de14e81368c4716140bb449981fa05dc11e84a501cd05ae24c816a8bf7101408941658536059220dcd090cf90e161c7817682db05b420d85fa813f0e1404f45a189aa1684024460f84f20a640ba460d8a3a1432300c36f022517f67148ebd042a0b0a0a2c51b0986118413181448bdf01540ad8153011a069c7268264861b3ad41ff830d06d20d941d8828f075d178e1c4817689ff13fc5e14599874a155a254c4a9081516465918b2d07d22c9a2b4c569163515b621081b686bf0d7c0bb456b869233e22b4c4db168d057e0af81628abb028c71f44ff89ae2ee21e2cecd179a2fbc1e28ab689a3186408544cf860609a2265c4db17fd078e31d8642813f078c04f44c5856e0af410844bd893e044a042c0e101ce10a404244b382a60382238cd0702860ffc14982a9093e11c475c844702ed0a1e12b828689270d643fe831688fb14a42ae447980aa013c4904305860a0b7221cc4a505ba0e1c21c4471876611c41db40338a4e0f4c019406d8592003c064819701a201b4022c303008911a61aa8d4e806700cc1d9446584f205d2019c0330f7d11460198598887300cc3d843e180660f82207c033102d100601987d4866700cc19943af80662022119c0330465) (ReplayFast.packedGroup 6 0x1940a18b57196e02bc044c4d916ed01960328143004225fc04c802f1739019613c814310fa01940368735011200840178b7f154e25dc0fe8dcd1ae218e41dc866b0f2102265c38b9f043a0fa401089811ae20ee40448aaa8e6b026417d8735004225cc4a581fd1b9a18e433588019b62394a3f3c32504e91d5e6b8875704e9019643e827902861f9c443887e806f0f4c01b806505b6127440047e781321f9c4324887910e22260178b98910f0f4c6b88021005e25da3f3c099015e00844bd40af85f60f4c0578d750fce0b6a442c3531aa121f643e814290e321c4523487d804225bc04c882284f3050c13c82c719e221f443f488381b6365c0db487f89b200bc5cd487d8132219626c802112f909e60a18b67058e32dc5b08b59043a33c45b2827916ba0fa435b8aa484f30264010896e828701b413c814316da21945ca843b17262df443e8b891aa220ec66383531496093c08f8b8e90fb21f43bb8027149521f65c98b7d043a2e545c7862507ca09ac70245e78056179a432c14316da2d6c5c68865171200bc5b6486589b22e44293847100562c0a0a1c86509b6050a3bbc37310e1050e13c8143073601b45ab8b69101a1ddc5ae8d5110760d4c5238b63069e21c60eb8e208eef00844b7826b1d3e0f941a78d4c864700ac58041438eee0c8c26d814290cf0ffc38b414396c2149c0158b010286208a2d3c87105dd09e643385a704f2105e5ab84db16d909e613c882309b62e245be8417108f13645c844178736149412282770772093c20b427984f232dc5c6427989b632dc5b0414387fe050c05982788b4f1e0c42387830645168e28e85a70b4633423c4c1bf0f12350a423cb9109b22d6a3bbc4db16ad19be33186070cdd0d161a282da8d93147442881b91c79081e009804701e6211a055c2c70f7902260fe862c80db1b245b8806d013221f2036cb7117161b243bb887d059200441038117008b003400881971d3e01b46d98045011202aa3bbc87f17151b263bb8b708aa3154410686c890ff136c5af4207840e2e5c0178b708e2f149c05982790e2d21c643882ec840f081c5af887f1716220600c843890ff2e8426b8eb11745081e5d0887f07e2136426d8ba317161f1c1e9875105f635d410382da90ff13645d08ba309b62e2c3e387d890fb00bc5cb4561836e18342bb85608e8711141e84387870e1d0a1d2c3a508e50ec61ff80b3076121ee0178af090f3136c626464d893a19322bfc159012110be210857f085d21de26d8998824b3a8409248759d42342a439c02d12bd21c61f8831090df210c608486d89b6311a435c4ab0bb9219e5c9886589b62d9a233c4bb08ce3ad2431c023132d057e0af80e0905b00844d84825909617f23e1c1b90a951db66908757864a0ee418a871999d21e4234ccd691aea1a061f2834f1a9d194e70c848119de039a076c1b901d918761ff80b301750ede07e80f9047a0eda1cac2b703b501de1c5839500ed085e1e9876d042e0b6a2f9c25303e9012665f8ebd009213ea1aec35d105901261448048879f02cc75743b781663352028c01700a217f2054c0a90f860e3403b431d88860d1c18e42159caa085405041e9879e113c0bb832103d2001c1db40bb8176039a16bc0b50bc60e3c16b82f90eae0ec2115c0190e0d019e11580668bc7120c24483b08b67173434c43df876e0ec429383de8b5b18d40fa44038d02399430e42e988060fec1f8875506b60ba43a482da880735e41fd83f10eaa1d24227831c85ef005441242058b660e442d6414d85ee0b6c1c38d78812705c402b853f06d23a4c102814d093a11842f987191af6024a1fac40307e90ac63aa83cf0ca6178c16e40af85f600da049c093015e38041588dd68eab0cd43aa44499caa1124050486180b60eac18f41e9893a129418d417385b633e41c48172807b19f402986a9012207a401e485f9d26120c29f485d9aea0aa4188471986d21c6419782eb07ee05da428c1b90d010d061e98244860b0d0418247f39d722144177444f889e1fca42dc33b066205da42cca83004e304a42bc02714ed214e429899690ab1364584485392be267c17389708e471c8c0ba438585da044c202838490a30c040bb484d83320272105c20b02e9212e02b833705863af467c8cfd02020f72415c41d1055211e67d882f05b901fe02b807f020e0db424186a9012a05742334845977a2d7c5f182e71625210e60d843b1825077e0e781d303be183c2a54841999e05d241fc027005e27aa41ec3c905b520ee1aa8d509073003c41244158532105241bc2c91a0501be0378d0e8077144401d428f8be60d741474835883e1032412c2cb10490dbe011802f13050a3e0038ccd06de17cc1478425105b0dac0bb481b8166206a411c02f16b920865d5881b80562c4240cc02f1769205e0178bae902b00b45d5480985f20fc417746d38da600ac40446d38da628e401089368da7009c01286d29023108c0b74809804a007c49d4807878633123ffc7ff12e917de6c085f6900b10f42fb47ff81de26fa3fec29b011d191e00381130c8e024a3fbc47b03491fce2218176881f109420741e583ca07a403c47ed8096069c08a82c485bf004c16f430d81660c3213bc81b048902fe13b80be819702c4065414d86d20532067c4bb019d09b60ee826c81db03b43404471816611c2088c2cb0221)) (q (ReplayFast.packedGroup 6 0x8476889c6914f35140d848a3836200bc0338d450f46026428dc0210a3521fe10e86b6836300bc3f681b100ce00dc0f6887f09b6228c26c8dce91471364444c62b18dd21fe21e85538a4a0e6c12282770aa60ee41278cc88fdb00bc3f645538a4a01542e082770aa6097c2c388928fdb019c26d8c69059233c40a3463d804226a2314c0210056259a0d8c1ed00ce00dc0d884db00aa18f401786288c7b0b2467884d91da23132314cc47058e347c6f841b180ce07b402a84db18920b1c68f8628822b045402a80a300f206c431e814381e2050a31ec1150bae1fb2146c02112a107b6013806703da00dc14680b1016a21fc1468117004e019c0f680370162000c4558439005e00ac31e487f8056290a22ac02112850a36033828d004e07b401b82c700420164006801308a90a36017828c90f300844a24855858e229a425c4db10ad0afe2e086bf0702052415f84f69047136443c446d80b2098c261846d01dd1df61638d1e8bcb1704292826309860d342d784650bc90e4675983910701119629284648ee70d4c3d5474d8c56312a385c3e51a1907b665b81ec8cf7136426d8c788bb313645a245a999e21dca28dc4d913a112d613a84b51ae10ae626c8c4c83db00bc15c40db89aa036c0db800903da0924723817508a217643dd445b89ae2a520a0c21902810dae26d89b68647136c54042b9851a0ae40138d4510a90b6612283b905b22bb215cc28d00ce009c15c8ed11a8a0b4e26c8a948573009c14682c719e2136454842a78a4a09da146c4db004e29fc16482d2828f136463c40678b72019a062c02b1629019e03380c5004e296c30f822e80cf019c230851b0c620a9c15c8369018a00bc43f40678572015c14680c505960c8c22d874d1c62338c75a853f06d6136c059800319e6019c0a385a9171113d60178c5486470ae414680c509b62e3404988888573031426d82b90a3618c423082a7004e0cdc54142b989b60a340138a4b005e19ea153c0b5057103161538649018a0c8c411861f018a13d4191c2a70e160c8a153c02f054d16f608b85bc8b631df452a42a7828a031415385b10c3e2d722d8c145018a0a9c27ac027148d0a9e15388b309e90a9e01782a709ea03141cd884b0126376a27ac02f054e0c8c28d836908c218c402b84db00562cf4058815307910c8e01782a7018a187c19142a7805e228a0a2c4610c62098c26180ef09ea051415385b091470314451867b11670cdc31848ad804e00ac51f48a78162347a33dc67b004e229a33dc8ad004e136433d8a4e9163000421c48af85521d52456c027149922ae0158a3c914f00ac51a48a389b60b2c01382d389b233c454340c585a600bc06248939c8e05d41628cce818b0e6c062444997920b9c58840c588920a3406280931312212c22440c5851a0b2c062855b0a52229a062c4490c3e112402b88a3051a27e45598bdf02520874062889303e503165e48ab3078218e43048893018911260178449051a008401389390132295a224c449051a009c52a48a994ae0d9c52e444991460b9c08b828d01fe00840138a57146e24e444582eb85d6216c22448a7993e229a451c02f11460a3430f8bba914f33cc5ef48a589ae2f72451c28d0db122860138938913f27643de89da82c70abc0b1489d942e1ef450a489b89b23202146c02f0519217e1dc8d708f4f0084013893e8c4300ac0138a3c85d70fdc079815e851b0a3430f82cb05d60084013845599e21e9a175c28d0c3e0b2c04c802719e206ae26d84d9150d024e29f845510be0da4749809303560baa2d5c02112810a36169828c8a730b2c2d5428d859633cc44e805d059633c431084db11360e6c010889f051a26cc4e38ebd03fe2554218881e851b0e6c4258c7118de07fc146863915be182429c489f988e26ac425c0131095227626d88909137286426c88971441226601089c6912f04041224895804213644e3489383f217e4101489180ba00840138a7f1282223e00985fc911b0cdc13a4513804e29e201dc03b0a25222e1b284550d05221e0138a8e90ff136c19b8c6a8dff009c53f441381661bfa1c3c02b1679019e1c3841300cd21f626d886589b231ba310c2cb19e216e4432862090e3009c54148658c3e0b2c678802710ab136454b4847804e29ea400c4d918c5188626c8c8e8b5716ac26a449380aa075c0d141cd839a124a2d4c02d0b5115ae00b856a8ac313d43fb4417882a0f8e28e84f88647136c5c4424d809e003c006408982ee0bfc2d34037806e09341918b5701560222191c24d082d09e60048e9b199d0936126803704f202ac2b0407d802e0d240df8d4300fa0f8c67c427984f200dc126806101560c8c5ae8b6500da0e6c40688010c420d3c1aa887090032d745b2806d16c60d4c310c5f71549158643f86a700562152191c6a7064509e6126803704f21582103c309040d15860158b070d4e222213cc52b19d9093601b824d16b6211c3de82c904f1093601b84db1046327c291824c873b07f40f94279805e2e220a1c199008101962948c9e806f01945bc814300da09e44b88099061235c45b783b9006e2dcc1f4862116f61c846a88885073a0d3c5ba869b0ac100de032814304f225c41848b57196e00dc044427980ca050c036827916e618845bd87211bde1cd617d86a1100118865ab82c709b2188213cc0651bde) (ReplayFast.packedGroup 6 0xc3422e82dd089d051e01280d1028d127666f8c408717136c608433386460ccc1c58a51005628dc05986d08717009c36880b3071511c60138ba886670ccc0598471066602cc26d80270fd912660158b4888e3136c4558a6686671b44191c0d106462f2c0688a59004a2c4c433870e86470344191814789b62cfc4338146864703440128322851725ac26b896283ff08045d940e1955a07fc566406b81c201aa144c3ff04d50716057828a81fb13644d140d181fa149c187847101a205ae02286d281fb0344440849d02d6126418785e101f905ae1db80d1193e149c199849d093232dc64f8527051203f638d8a3c81c30ffc30080fc80d701ac05983ff1d72341c07e8809038a12b40b580e0876f14ac64f435f83720cac4138e80815f149c057433380320f7a068c0d106be01c424e8499052628da057c0af10120cca1afccdf076e0ffc6b482891a0e0c3c1ff87468513341c15480b307fe0b2428e835f0bc636943f284f7051216841d843b78932127425e41ab8356136c2ec41ab9632135c587419f904613fa0b1c1ab0b6103f6683846f01660ffc0358809033e057c1db816301f912f652284d9146d127601380d084bf097c6b44499805603421efc64f1a4235a428f84808667368419942dd885a057a128c4411a6a094c32d86370d5a0942068c2dd01a20114532801d132d04b675884d71811034616e804501a20a4c36940d185ba034402288811ac6299a068c2dd008a034409686d281a30b7402286d31a0e219c15480b307fe0c3c1ef80d1003a1dfa068c34f008a26944d389710cba06e406889a087bf341c43382a901660ffc32940d19b4a178c1af404581a20112174c3290d750116164801100890b7665b83de85630f2c15841e9879607a212fc2e904bd085610a82dc865f0cdc3ee4049866e01220f2c2b703c90c361868d0682e716f42e940a9865e05ca028c051015112061e58748874b127425e416d8bd605b219ac48107490c7619a831c80e305e4038416b893203e20b4c16902d50cce05a874a811321d41ef830f011200dc22082530eee0ccc32f834f062e169454e865b161607f46c1433384a611041998b0b176216cc5da43338e62094c22085a5069e3a7c00f8876811302d42f6852705720ccc1f880888bdb0d1c2c0c7b51751097e01a825e87bf0f7c04c82fb08de1b4a223c7c7006a160432780af0a4e36743a543df861e1e8c1ff80b302263ae41ef87990f460ffc38b844710462e9a223c7a307fe044c1a7826b0e2e0c3c223803710ea094c69a865b003a18dc4c18caf1345111e1ff80b30552044c1af85e30e2e111c2f648898e622c2a3d1c7a30f3121d660d87f989b62eda3d1c7a3004a1ba23f9c4cb174d1fb60128b2085af0ffc16b81128f472c840128a668eeb007c4cc474b8eea111c3a5474781660b5e75c83de833f0ffc035880905ae1874256819e8e6700744c146798e6629d2329c5e106be111c2f185ed8fca0ec22f0c3ff1d72341c6b480b307bf17841ef837a8b9f02bc01a827707a31474327438b804a2c2a15cc0b505710d1e26d82d989b2305a15cc44707a1067e0cf8447068d0a2e6b48d7507a60fec0a6837a84ef35a412fcd7507f60714728837b0716085c327423f86c235e201ec747007901e60df807883db098c75141b1807a1fd208ac52500aa09142e085e504ee097c44980f1047e038c3298204817b014c3be4071805e06c403880bd03da0ae401587c70cfe07f433c811501660a2c6b883d30f15045607f87c7001633cc00180b7192208740f980210c7213644e18609191e045416c8a1e888b2bb40698ae2857306c4038802b0016136426d85ed016633c464041b1805e02f41cd8071036207b403382b90f8e1e8c01b84d9005611142e747a3887a03fc25a84d90042154c4e347598042255215cc0bd00e2045c00581b103da019c15c80370162136401585ed99e22d1215cc1170016136415c8cf11b9d0ae621e80ff0aa6222205ec071017a00ac35984d90bd902f601780bd00e20ae43e386de8573045c15c440f804227420d8c0710fda1f1c05e80670f4502f63598071805e06c40f6826301de103c03882c719e602f46a285af099a1cdc75184d9138e007c5a745af85f616a432782f309e63a5416d4071881e06c407784c303da098c2d7830b00a601c22d7c0bd088b149464f84c303a6098c08f8053099a1cdc2e082451d66224c2f28ea3047e1d642c38572881f06c40f6826309861bb409181ed00a61df4185c02f10f9048e29282630b82091475981230b5e0c2c20741238986074c131811f00a6224c2f281990ff101c6164800d003601c422281230236113404687f305da0bfc32646ed80a63a7c376808d050e21d2044c3fb01111e8e01787a290cb32cc348c41b091a04fa2d4c69105f60b1c029815310ba11341e4841b091a0b6a245c021135d00f60a9803c88b300844da444580a611640ac811c87fb12241ed41b1996e06c2145c02109b20d044e341b183da06c414580550efa0b1c01085a8851700bc65b828b0362136c6fe428b836207b426d88650d4a3a7c181826b11360d8429685a707fa0a2c222848b0409226e1648cf11135219626d8067006e06c40f68c6b059a328c50c8c4715be04a443281fd0f7a31c410e81f30c72182474882448363019c01b81b11146229c26c802f096a))))) (q (q (q (ReplayFast.packedGroup 6 0xdaa11ac0350592276467889dc824f00d43b78035182503ae0228127019a2ef4066812709b6026462440cd813201140e28127046a033407581170bcd03ae0938236819b049c0e28235006e08dc066826b1d3e0f941a782890652136c47480eb178d0a265dc80711a9e3142066c2c9019a11d45074237806a0b7462541c5813201143f98127808a026411b80c1024e0a245e58ab5038a2fa4135847f07ca10245f3875b162507160608ab507820b2410e826b07ca07141cf8cf10cca2fac34b8611004e0e42144c4db01820a2463d847f0cf50a260608ae103fa08dc0388c7d043a3734319826b06061a5c1f286110ac631dc2bb81b6846f03040688c10824f00d43b88c748183026406040f983fa1eb2060c04501f203041ff8127059200d406980cd09b608dc19482890e7a23a2144cabf078209ac74f83e5069e361211bc4db13fe08dc181843b0d4108de4f7870d13fd03e602282c9006a030406983ff019a049c1d88035004e135c26d8bef17e627ec52d826b1d3e11fc194877707ca0d3c5f88bed0626087407c416d8d2e1842093c0450762030411a83fb006a034c075c02704c6130c376878302c50306022828907620304075826b1d3e0f94204845a81d700d41358409085903061ff82890762111c22780c107e22f52060c44f08ba0b241358e9f07ca0d3c6a78d4d190e286c5748431086610dc10e81fd0d6e009c6e6862d151618cc31c83bb08361a5c3048cab024e158c18980c1046e0c9c0b680ea88bb09ac74f83e508b70d3c6a78498889f00d45e68c8519062b8c135821d03fa0f940f980270c662a0c34b87770c2231fa223c2c907fe345c01a826b06063a7c17984a5098e108421184e502de14741bd442d80562d02144c3b1008a0b24679826b07ca00d4144807105922f4c10e8cf117a21adc55843b187620ffc164803501a60334216844709b6113c194826b008a0f944748bb6889f01144f9444789ae136c16480450fe110b601a80450edd0ffe11a83fb808a00da1f8c26b0d023a7a1d8c3b1008a2ea21dbccf118350ec601a8c13059209ac74f83e5069e0ec46a78c1a876333c416c43ad87822af21ccc3591b150c363bb8c1482b3014c01a8d55022602440ac87f4846b026411a429383f2214211ac293046a312426d8045177908d61d6823509b60eda11ac3ad07320a4c18684db07e209ac02283b107ca2fac10e823487e30a4c1d6804507bf1e0c0e243ad87320c3414983ad059233cc63e83df099e2cfa1efc21b07bd0eb6149830d073231ec1d6821d00e231f41efc73d04690f1e1e083a784a615321ccc399074d0ede022829301fe00d42678844876301145f443ad808a2f2a1d3c293008a2eb21ccc4db052630421c8cbe50eee2962186c099052600d463a8293006a136c0228be285270264022862b07220a4c18643958096120c243862e87230a4c01a874c852718ac022829286f30d2c757429385261a941bc803505923a7c1a784d709b62fbc5f68cf108fe2fcc32e8bf086f300d45e68c7f0512321426c8c811d3e0d3c32e847f19050cce6658ac286471c2c1284293808a0a4a186c03505bb136c5df4293852618ac01a84db05af1af45d742d38dfa1e5459342938c5600d442c428b86b21972144cc1300e22f3212fc4b3038f0bbc21680ca838b135c26d8be680d700844de4035838e071401a806b0552341c2f7861c842701542598d31047a0e6411441c7851201aa0e2c29300d70edc03541ab8042063e015895c82bf007c585412d803e2cba07ccda70c21034626d8bac811327cc26d8a0280d70224440806b01f20b240158b310c26034207cc12d17fd0226035808902be03e2044c15f011103e65dc84d719be2f0a044c06b19be208a035c03500aa0b2407c806b011200ac3ea8019168e135c66f8b548113057c66f81ab005601ae07c803500aa0b2403587d50032306426b849c80d701ac0af80f9185e32dc04440f982be03e40e2818f008a0b2430980210515071607c815f05922c843098728831f03e40af84bc81f300ac10f80350eee057c1e382c9038e011465b80f9045a063c0e284d70c2607fa0e2c1c51586097c4cc41c7806a1ddc0af82c9196e063c309822d043e01ac07082130112071c40742779c420de4306425f81d21d820afc15f006907fe00f89a281c303840fe81fe838f30ac2e68c30838b30542e68c1a831f1e944358112830b10c41c88d8c82d7063c31f415f847e0bec6b485a709020d12068c4d7167101ae30f803582d601ac06880b307fe00d402282a905ba3ae423781c7089e057c1d88ec9007e06120b5c16b0069051e02e88030bea0a641ca847a81a3117402d830c80d7034401a806b02d503460a380d1038a2904540886708b507160688147005629aa0b2c51d03723a046ce848e828f009c01a80d1008a02be00e899c806b051c0b28035028e034452c82d3196e071201ac14702ca02bc0a380d1006a026400e89d2815f051c057816586ce097a057c0af0f8e051a057c55b028e0b5c65b82fb04ee02bc23783df19da35a4223800107e20fec1d683a70a3e05940bb849105b50b5e0a38cb70b9d051e0a383670645051e199814702c6149c04341478666051c01282d7004e0b7458542d7804a000c06882d71625051e1998147004a0b7425eccdf03550b76001800107fe3ae42378d0706ca) (q (ReplayFast.packedGroup 6 0x8452840a18836028410d861f05f208cc25f812285f3187c00d86d3018702c436840a18186106c050821b931600845d641199142260a050c6d304360d9408c88af0141046610d8365016205c42258119063205dc17c83f7079110ce01389f28437124417c87028187106c061861f1779030e20d80c30c3e2f8a061c41b0866187c55a898b0c3e2eb421b86a7162603a410d80c301562f9a21bc61f175a016407f8be90b9a087400f85bb1626054c109843707ca10142188463090e357c42444379aa6084c12783e519ba07da219c61f17d510b655683c117510bce1798423976e00844ca43ad875a2f4a20dc0bf077d0fee4c28021174d0f860138bb6879b35ac5d543cb80561ad20afc02102bd097e12f86a8877f26245d5430d82b6099205fc30d017e135c3cd40bf9d6202fa1d8c383034d0c36241844f017e01541cf80b30939094610b82b683f7017475e818d066e110c06083cb0859045600b8d12817f0ec405f83cd022a113a0b9c4b9094a12b405d41238af206fc19f88cd0f7e01ea08ac81703f605cc08a80bf086e00bc1b784d71766048c2198552846301547238263099a3a8a08ac1150ab605cc05f802f073e2eb45db83531b16353c1df83e50d9a08c412880368463156c3668bb3046215f413c80550e6e0c340d3874f063b09741118174861b074c16282231a621c042b8411582e602fc186802f06de0e7c26b811517650c360b9802f175a2ed44428bb682e707ec05f839f00aa05cc033814516ae0c340338480861b019c16582cf061a11d455686630782181c65881f90bf20382186c081091e359a0b9c173005e1202118c7bd176505ce40c82e30ab60fa40178bb709322d5c0b9866b08e905ce2ad869b0c22086402a81531a6211ec39280df0846115c1f040bf817e0fec05f817317ca2fb4186845d179d05ce18680bf07222f3a05fc1fb061a02fc1188bd5063a2f2c0168353179a002c0b98d0d19e611ba18ec231097a2f52118cbcd04622f2c1a9802d087622140b98bd304a61dcc32d8d8b0fae3b32118cbcd005a05cc21f825302a22ac45e9871d0f9a2f42085c65b0fae362a05fc30d063a205c01680bf001610dc679835302161dcc21e8e4f0cb62af433485f707421e4c5fc410b806e02c43f140bf805a02fc5f985950ba62f8c40582530086196c30b86ad1996166c4fd85b706921f4205fc02f176e1f044058253175a0d4c3b98d8b0cb6185c31b86ad021617cc0fb859b046202fa191c35306450c761c8830d89060c3428f831d0aee016401b841b096a10da2bbc77d083514ae00b83491b2606fc46686f1120d147e02a849c89ff12fc25c8462861b0c3424144cf81e60fe425942b79c520634148c04900ee0df20aac05d055a0adc0ed8e4c8233055408c8ce5052217d225ec067175112be02c8cb302a6354c1438ea0893b1df41b74499887e094c0a8430d805e0c32248ce550d06115c3aa43cd822e205a139c3cd04e50ed616686910769123e5288ca313e505060a0810c8903135c2404483805e2ea2240c7cd176511ee0a98dc11a6111d65568bb507821cfa237cbcd07d22f4a22ec023131e031c25a84ae88b7393c01b444f80521ec2223c4b5006d10de0178bac886710f401b42b1866e14b47188e2503d2000425d82b0885b0c1c16d441b8052008c49c440184a610fc66543ff8d1a34f2186c02906190fee0168b1687e315f43a743c9810a0b6a1d8c02f17610c36011830c873f00bc6d543918006001c412431d8052296a10bc33707a61dac18e8216864f1144420430d94a201cc4c14217842e38a212fce011aa9030602b835d10b60c7a035c25f004208dc12f802700d60bec038830f01820b240158d691aea10e476883e5069e005c01b8d4f1a9a25244b68431027e1a441a242d99b5a0c5212fc06b1ad235d41a783e505b2097c11b8d4f046e35a41f28d75069e10e400b801f165e22c43e382fb061e0b24768801d1a9a00dc53a843102a6219441e42f38d3208da0f1c1e30be50b6612f806b046e0c3c16484d91da200dc67887c7003e007459585a914e10b062f282a684bf01ac11b830f0182097c34c89a684bf136418780c1059233c44d1406b89b60b6418780c100d60b6401082d9043a01c411b830f018226fc21d87a70eee26e425886250582258c1f2825f006d0b6626d8c19061e03044cc8237006a0b2416c8c1b10860074533830d05e60b0401b801b003e19f459042f3846e0c3c0608999006a0b644218c1b003a299c6a1824f0ed20bcc59042d98f060b62179c2a9046e0c3c0608ac303fa07d431c863b0cd6190c729803707ca032a160c5cd04a619746968d3285130074543423f8b9a1b2a11bc035061e0304093898d004200d45d78127824e0c3c0608035046e1ddc11f8878846f08dc0938021061e030401a828913ae35a44ac83e503fa00ac4b486a713b60874308869f03e508fe0138126846f049c0108236824f00d419381270eee1742093c127006a0e446198a6d076208fc055839e847f00d461c823f0872005c0008d75069e35a41f287c705f60c3c1648c370cba00dc16082db1d2a100434882f2858330e41a7832505820c4c1e4865702a61a5c3028b26876300d43c1839f89b230d21c8c01d064d0dae28e848f1b490c9e18780c1006a267a16ec4db18250a264cf807113b908de18780c1006a) (ReplayFast.packedGroup 6 0x3a1a0d0c337034109a6204831f04d10ff6194838587820cc638c8038807b054c16487df06e600f2140c28107f9097e154825e863f0c04065425f90c20eac19d838480b7016c18f833104bd11be0178886828f0d9c0a341b580b206d43e4442380aa0b142114443805e37b21c6c055012a023c1c6817c8847069c21181a286b700bc36d42bb804e110c0758a8c826703ac4d640ad808a0aec707813303220d6c056445d804e21e20c1c1c10305115619e85f1109d081e10382de889f070c391444b8d7619d42f94449805e22b2222c05519e9110e0138454886f388425587ba885f009c2174433804e2a4a16fc19706120b7a217c02f0b55081e0cb8206885b35646994423835e09740ba41f1806a07c2181c0350605108605884ae876b02c41da44038032100a1a1c0b1068501ae0bc806a824f05e409341c5861e07121cac00f0729033618780cc81a700d4069441d883610742278a56883b0b8c20d8a51014222a401080eb1271106e0138029175602845d8836701d61cca202c43b0ead0fee21d876d1b350fde26b8ba887eb085c19b851d0fca19dc0244251962a00d458841e9806a085c1288337000233e43ee807703d10f8639b817487bf00945a843d580b2215215fc51d057d04661838118879b07f43c382a68797110466541418c2e18dc0a04115858e04520f6c43f04a607b21e4c445022e2b7a1e2c05d111d05063348253087e34ec0a081f6877f0fb430243af8142263a1d6ca7b022e29da1d2c9af022e26a21ccc0a115710d66758887c869b0d4c282434382a6046a19cc0bf17ad01e605f8078860731d411b8c4a85f302845f242e1995619ac00182e085e7149412285c1069a0bf2175c1f30ac607e434342e781422f3a172c0a117ed0b6600181f5198a18e41dc8cab05b10b5e058803684370ca44744215893e033a0f6c15f0a66332a0cfccab0cd60b943d5418f8146003c020415f83fa17ca03cc07917b504661ea82da81b312dc25f840b0175028628080788127138c2b8407980f232dc05040798142024c03c80eb00ce036430f888b174e2ea45d780d3028a2d5c17382eb16150366049809900f3024c05080bf17b204645e480d9079a02fc02a8bab1c8e057c00780a3099a01e20afc0551566391c1e089f906521d8c0158b5d03da2c4206cc0d917ad046605f83cd017e04645eb8bd9012612d45ae8bab079602f208cc0bf014203660338baa8127046420d80a1012603643c1819e81b302845d38067177a08545df409388360284049815f061e063c02a82c90f060f1410d8037087a34ac3b183a105fe0c9433386590f560d3c08984d50f12006c0be8cf50c8e0364048421b80aa133417c4215861e1e0c6768ed10f8e14a401b85af01dd024e049861f07be2f2a049c18f01262ad40498bad05921e0c6b48cf317ce0f9443f8be8831f08540338bae82bf057c20d80a1012600dc10a8ed10435057e050841b02be0b240c7898709ae33c44c8418f859233c4010858082bf106c050815f13061f1c2d4818e82bf106c05087c70b52057a147c79317b9050e1e18494814302fc050828f017e028401a814317560b5c5e4803509ae3ac45ee42d780aa02fc01a881b0ef90a3e01a83cc8517004c0194143817e028401a83be8217162472e8cca8143042c0a180eb01422e9c30f86d88143042c0a180eb01420a3c181805d05e60b5c14582c9067211c406983c7049a10ca19cc2c914aa034c1e3824d13c50c0e14783e114c50a3e0858233028502860858143014208cc14742f3911e03aa147ca47004e2d5a0a1c14302310a2e51380271559050e1fd84230216028402a81f1101a00dc10a81430516086c1cc802104a610b43b18ea9037e1caa145c21504a6006c67a80d317962ac44fb8ccb0c36190a10ac23717c507c61b4853f074a07c2107cccb19ce34da0a1c0a10846042c3a0880d028625340108aac828700dc129871d1ad23b441f28be7109202ac5f4410b814202fc5598bbb17c22f645ae8253087e106c0a18a5702162f2408b83c11d56153433389f90cb220e439c8bd68217295c38e8bdd087e094c1078bd7051639241ac810b17bd083e009821506720bca0a1cab317b22d7438e8bdd087e094c02a81431792112408b83c11d5615341078cdb0cce19b44fc81f90b6e1aac31d800f049a20e42ce8d3703ee134c5eb85cb17be08642ab85750ec60fe41ed848d0ab9050e5ec814300aa1df45ec8ab3051e0bce4fc885f074d050e25a8bd6814302840a1823301d6055407587251d3e0c0c1358c9f06ca0d6c1d783ab08420fd429784e509d606640d6820d09e21562119c61f01d5050e05080bf17c202fc5ec8ab305e62f5c21d8bab04662f2475586670cb21cdc2c48e4913f2295c00780a3119a00ac162814316210bce05f8bd917762acc1198bc9022e0f045d5802b162235ac39b872510720b2c751813f049e10c422b8cdb198a03042db81f90ce6133c2178559083a084a119c0bf00b2215441040a187f6106c0508059046e0bcc17c8423073200741a18232873310ec4a689871d56135c33389910d56350c23f824f1a6e264a1a1c0a108360bcc02c82f90846057c6a1824f037e08dc21d82a901960f94202840910920d0c1d6878d09f90c661e0839885f3006c17c41198232007411942f999ea034c6be8ba885e70284179841a8467))) (q (q (ReplayFast.packedGroup 6 0x104c0128b228603136461142ff866e131c03b80a90af60f720a5c18d05fa052a172c0550ef90ace42e82fb05570f5c1a2428d81420a16010898e850300cc172427d89b21072139c405135508fe28e856d0a1a102a11ac033006d085613e8074842307643fe40d982a6036409f821508c5077e019822e839f0ae40298527076a054c2298273014b05dc05284a0835b00bc36f416180420e92072c02d1675026e01786fe806700cc1088eb103d6055401981b90aba10bc01982111d621f340dc88030bea0d7c14c82290aba0acc1a581cf058a077c20a809b04ae39ac27c84df06761ebc1ed84731d8e12e40b080e5090d05561b381b9100617d414c861f06be0aac0a3815503b606b41d58521060213a20f5c1b9056617d4401805d0e4e17e40f582090c1d07460e8841683270e0414e8eb282d700440c9816a841f094c21f866907fd07060a98287071a0494211819d06bd05f61628094806707040be80eb0066083c00a8135093a141425b420f82fa03ac019828c838300cc108817d006a03ac4408191096d05f601981b902f906460dc835f0f8601540d181cf058a077c20a809b1cd613e414084df0f5d05f606484ae8067084401982e301d605f40c8832b037222041e781c100420aec4ea877700aa1f0c1c789ce838300cc0be8021026506460be8033006a0b24108832b037211fc6308a25193222041e78c7b193a0f1c03680590e6e069412e84d506be05d40c885210a8606020bec03301d60b241088cf1065622040a4821103720d7c0438881047e08d410782c919e20cac1428027004205f44a4893300aa1f0c19481a308e20b1412b898082fb0f0421d87910f0a362c33386a1069e196417f858902fa24840e08d5512490a16164821119e20a1401089e0850b0f04195843b0f22199c32c8589004224c2107c2c9042233c401380210f4e0dd41074235847e0b2410880350a620a140108234850b06e4142802108ba275c02a87c3071f17340d1824f0396334c1adc63b06b50a1610885310042227a11fc2c9042233c401a888105c608fc14283c1105a0cac108853108761e4433386590d56162444e8a13039a34dc4f38375849e1f0a1adc68b0d62140c2cb85170e290a16171854c847f0084142420f806a26dc49f89bf137a1ddc21d8cd3047e26e2105c253041d07060158922830f0a7c1f94183802a36e40e08183030e064410542778b8207241f14033865600ca0e1c04d01460dd42bf4033806606e4064835a8067070c1088033079d070e017838f081e070c0dc80c9095a0ff429d40878a461ef40438276838700bc0e1440f805e00cc29f438f859a184c108436b804227220e1c1b9019211ea0b5c1c30ce205aa1afc20909d509de0048704829306e428e8da506d60d7c25d838f029209da1e7c1b9048a10241a581b90e4e1d0c35c87b8863f098c6a9846c80670064019802f0e0a015415d403380320844019839b005e2144382870703f2015428983cf063e093c15380270866094c526431f83ea009c31c831f14990f3e00c84790e0900ce00c8211005e0d2c019853a8327064c6db4211881e155c2078211079e03ac25e45638042256a2aec7e10022200c2fa8e630c1e061a103c05d0341065e0cb854f06121edc103440f9cfe12bc1e7c3cf081e155e1b381b90c3e1312144c2891375131640185f50532076c0f384c4881f0f3c0dc80c9005e226402e81a109ae14fa201c40518b90f3e19583cf080600bc64580eb081d100e1e7821109ae00bc2014195832a3a0a201cc6901d611621e7c3cf0422155c0178027004200ac201855d0ac60f041948763037215d4066896b12fa251c64f80ef04d214ba2bac0c9138d158e63780cd1375157651080cd125d155e10883cf09ae00bc2a682010372008429f80cd136e1e9c1e187c3049e331421e843b0ffd154e01089288a9b008424a453f804e11d428f8a7e8a77008423789c30a3f015427ec0110e09125662380cd135111e6010802700aa11e4075883e8807323c06689d884230064108428598aa03344d74211837221442018e650422396414283e2879f0f3c01a8495059a147c65a80190a7d0f3e27e802f079d14ce12983ca879f00d41668027004200ac54889c7079e2d3a27ec4fd0a3f135c017853a89fb13f428f82cd196a080401a802f037203b42998325004e10cc2258a4c8a7f06e442884031cca38f4108851d1cb114ee0138035059a11d41bc8a7e8a3f00d4017851f0372032444c451f8a3e00d4383801109ae11d228fc059016a0b3400c800c89fb00d429d851f006a00bc27e453b805e316228fc0190a3e06e442884031cca396410845338806152a28fccb70d9101be1848197019209d40378d7e8a0b034c3624075809601d227ec4d7188d060e00a8182821b10f408644f1805e3222275c1950301138e09f84bf019513460178af4886700bc21944bd80421cb44a944b7804e008449a44af805e1d62256c02f0d9d12ae0178c92893f00bc6fa4387805e0e1a24ec02112a512560178c8a8923014c01e448f804e2a3222ac6670cb611521fdc01907f5121e0178dfa89070f0c337853a89030084496447b804224aa0b5c175038605aa23ac02f1b7911c61e0876288130a043dc437392ca25dc33e8940863f04a421e84d0807f389c0db803f01390bc6000803506e61f7c178803d019e) (ReplayFast.packedGroup 6 0x54402484d90f9a30220c2c4cb02a302a4024817b01d6054423f84d91346007c3538b2a82a302a40a8804882f7012405482d102a311fc1a340fd806a08dc61440a980e601240548c1d0f9a0c02054c073009202a426d8c11058e1ef43d040a9859601243de8347066e09d407e4073809202a4294807309b633b460740738a5233b40398cf3005a089a039cd49061e05e4679800909b2136c0398c170b8209142be86f9077209e40fc8185048a133413184c3050611941a181da8153054402484d909b605ec0548c0f0156308a0bdcc1b058e062a054c4db09b237fc1638d4902f602a20a8c04902a2136426d8c3b015630520a8c04902f2136426d8151058e062c0c387bd1845062e3de8c42830f136426d807302f70b1c3de84051ba10546039830f181e306c60b85230afa1ef4191800904f200dc39b81511a86069c0c38ea303b50546291831d07e101ce03982c71a9202a63de8c3480e735246094049809201cc05480eb132e054400f8b1e82a301cc02480a901d6265c00e8a6509b62ffc26c82b3181102a60398c011bd601cc60080491806301c1a98c0b02a2136c5ff80a9180a393c0148b6b046229920a8cc0b181a221460282cd09b2184c60440a98166008c014899705ca2992039c04900e603ac035899d0152136461682fb003e2c940a882ab10b9054600e8a6a815301ac1c54073809201cc61280a9005a2cb2054c179184a136462084db183230f47588acf005229cc0fe8c2f02f618e40fa824f08422de4153808b82be3112039c4db09b201240398c0f184230740bc8ac503fa022c60f80a914d2062c0a88b230b22087c3124151983e2b1460788e311ce054460e418b983e308c60e8c2700a217941dc8185806e0a9c21e886882a307f40bc840502a218e438985f3049e062a0a8c43b0c3232ac3358317062a394c3c8835708ee0f9c1dc858d058e0c5c18a8351064a192c67c86610006005c19680d90a6600da054cc23183a02a461385e5006e007425a899a815310140b3408b9d62308a039c04900e62b2c6e181fd09b6305416384d9187630ac0458c3307d200a453780a90c7207d4127842119e22dd40af8c3e815319ac0cf8e5316ea179461f408b81660a2c6e2407389b201240548073185a022c0168b2481172b1c0fe808b02a218e40fa824f005229ac210806d054e057c6184151985219ac39f83b91ae238e205cc0b101b1022e059828b1c7101ce0bc8049015213640398dbf011616440a886390d3602e40f981f70c2207f412782c115a102e61a9821f05a6221472780b9165d0546335802d00462c9c4af885f0e7d022e26c8dbf07a600b40118d7112bd01ce1a98179009202a426c81510052022c0398c35110a393c621803704c61082039c17909b202a4014808b06a605ec31c8073016200dc727865d15920f3461c407380aa0d4c163817919661df403985e5006e393c28c407381b2008c039417b995605ec05880370ee637dc3f3851882f732ac02a8353058e32cc3be817b0bca00dc3b9851882f703643908316811729c41a9808b14da179422d4151809202a426c80b302a201543be8dd109b202cc02a877d02f61abc31c87d90ea210c40c2824f03ea34dc0fc81fd0b322b420c2c0230309062e2108036830b02cc02a877d06821084039417b9ba232ac1a98d6d0ea1054605984d9005229c4091c28b0177008c49d40a989b613640bc8c17158607f405d8c13015237fa05dcc1106a622147278c1b0173179401b40a998220b34059802914ce015468c80a90c721a240fa824f034e072c678834d183502a60598c1106a632ac054803700860c5c0c28c1a815332ac16682b90152003c6e940a99ada04fa045ca75110a29b2028cc23048a309a024c05105a20124028805d1802025c1c8808a80a3132c024c04900a200d426d82d1182501460248123012e307c61b80511865025e02e8e29031a0ac410b81fb0521014602e807b0246012405c84d9066e38a40c68a09186a09d44cf80bb07020df453680510bba30e403b83890152025c2e68e970e3d02ee19b827507220174714818d112e040416d802d060e1b5c59385ef017502e60bc81fd01c202e456441238092136c60984d91d62305a039c94f134e057c4b8404980920b44024807b0246054403985da82a3136426d8783182d01ce30f84db14062b0c5338c1b004a2c8412f8b6d087e082a024c073073601740bc833f031a38a475e8337078a0df421884c1098e01dc1c480a905fe102c02484f709f60ee42a481a903660e8433184ed0c4e062c0cd824702f60abc11d81fd0ebe2b140168a9c828b136c6074073873605141c8807302a23714610415180f605140a8839b072201cc44b830101fb008c07e415187360e440398151184a008c4d2415187360e44039805d066e38a40c6815113360c0400f810116460b6c2f783070dae02ea0a8c39b072201cc02e8ebd08620fa401683a3004619944d3895f0d0a126402d8ddc828b01ec0918151028a136426d8c17181e280c5618c1916da09140fe81290772125c39f415180f60b2c26d8c0f18363064016849916422db439b87251d4604fc127843102a1016e02d8153069e20cc1c6433f89b6303c0148a668247136c60a408b8efa218a03dc8cd0b3e0cfc2bc8e0f090a01ec09180a301150e061c085b9005229b21c0cc1f14d2)) (q (ReplayFast.packedGroup 6 0x133c09c40a5814a01c4048809b0082002c16484cf027201e2052c07105920b2c05280bf05160ce2052c091013601040528e1f085604ba052c04101220354112809b001209b4051840701ae03740c7808f014a079c1ca807508f9035603880910136028c02082c90012003c079829107f2024c20380f101aa023c05281d903ca0e540ba85c307b1024e0c7816f09a6175404940f3826201e2048c09b0146010416682c90596029c07880f3024202440a984a9020a04f403882bf17ae2fa41f4821d0dc904f609e82cd05961dc409e82cb006e057457b8c9d0c822fa20aec2cb059a018c164821d0dca1b9c1f485e8827b0b3416382c905962f2c6348c7518f601c41f4806310261bca082c2cd02a60b2c16382c9027a0a34082806310261bcc37b86e70abe1d7209ec28d05960b34164806309b62034373821d005e2f7a048c2cd00160b24004809101ce129420540a78146002c0c7816f01ee1bac07180a7024308c411440f78012057429b80908137107426d82c70592026a053c00b01e208ec0714047998a311a020c4d3001e09f415782bd044204842c180f7047601042b788cd09ce141c0ed404184fa003c110812101ee08f411d80470082029c2c1823905fe0ad420f802f040503de1648583059a134c2b984a7027a20dc07b82f484070b241668e2b027a193416682c7059211cc37785c904061b8436e86e30a6a163c64a4121859a134c164822d024215cc253840d106a2042116c2490496063a110c2cd0592104411682a104420a84166822d058e1de416682c908220b1c14f42a180560b1c2b4429f853e1dec588429f858e0fa4372821d0d1d088616682c70592088437283ef07da1e5a13ec8cd04fa0856004800f058a06ec10a81a484fb0b242244277858e0b240b8c4db02e101d603a8121847a08ec0c74075852e003c090817504f601d2118c009053e0a8404741718052303a091c025005602b205dc36701d502d60dc8710815b030c53382b7024602ec53a8245077202d453680c314ce02b453581710462064c21883a10cce19642c489e504ee20a418b423182e2048c0b58de482e3030c3cc412381761e0c53a40bb8186299c0568a6b017605c2061c231018624ec0918a750f0607da091c0ad14d602d4536827d07f6107411880ad14d602ac0358a64815b02b453382d1024502b602e80ac84fb3794061c27d05aa29d40618a6485ab02646f3427d858e33c4118c23102c5030e05a8a6d002635c420283b914d6030c70e8a4914520e9c4f24231846224ec26c8306846307dc458823114d6068413e423194ca14c406682b71276299c11886a7003e28e2118c06b1102107205dc0b514da10ec19589e50b12196c3348eab145102b605682cb09ae1ef40b140ad817629a405a8a6d14ca29cc51483c109b6107405686510cd60b541d040ad86ce29bc05a8a6d0d36135c0b180ad0f06279453a83c7077e292412f8a38817708c405d42b789ae058a118c0b514da045c16584db09de10720b1ca710462058c53880990042251a118c02f1521080616882b682c729c40198162816b02d418e8a66816b02d401a8123846229a205ac31b016a299c1008a49006a29a401683d5147102d63bf831d0402292405a803514d2048c533431d806a07dc49d84db1cfe1072100ca6514d628a465b8a7504a6110401a8a69059a07dc016893b147202cc12684d513ca149c6658a710c2a08042d6431b806a3792183c10308390bfe019807108390b960268d1085c30a640f381da85a70ee412287fa8583303c3bb8a66857f30a4019807117c50aee1088264843f0c6c1d4821e832b0d942fd403b833a395434184f30075037e06f80e7032a377a15cc4d7184507de01181f6856310941ed41ef80a60ac40f78d5c85631aa47428d5c8557059c534420d88a208320dec1a5034e06f4228420d813a069a0eac02f057507460ea805d064e06f40e885f483331064106409d8f760a741938199013a160c14042a78066019a133c07f009209660508bb0837f09642eb40db8a3a1494122857b04ce036c0df8cd88387175415f41398146012c0a98d55038612841b1839502710a3e6b88309036e109c441428d805e0a2e14682910b1a0a341458107006601c420e830f0926075c0df84c313f200dc1948cb717b2162c1478762851700cc038841d00f20a2c08f428d806601c420e8777061e03ac146429180e200cc03c428b8b4633b204fc51d047e1bd404f86c685070f8c71d8da4850310dc40e417189b610720a5c28301560bec14088b10132052c39d806b1059052e0b8814a8507008417d8281013213644ef428180660a043ef841c81b302c465980d8848f00cc66987690c720b8435a423180460f1449d421f87ba20bc67e831a83ef0074534410780662f240388c7280ff075c08f853906da041c03f860a83672c8c0d98889164607dc592804512be007430f8a3883ef22245908b230e5207dc3c18b2e83ef071401a8b2703ee0ca44f880150a0a1b4a0fbc385153906ce04c86d3006a2c9c6ba888106d22c2c5928699165e2c7c030806a833710d41904049809205440c3847f0d25061e0a88c01030e218a087c10f0a55061e0c282c702a2301c6008187180601240cd8c05005a2c7c1ea8b6b0ee6196c3348ac1100a13220cdc013058e066c68c802914c9066e0598dea830f) (ReplayFast.packedGroup 6 0x306a09ac2e302a2049600e82c081ab09c438440b580ba1fdc20c8180800306e428e83e3050602d415a827f000206f2053c09f181e0cac3f5409f826a2eac18083490ad60b1c2a287d080eb3ac4068406780e60cac032c4d9175500f65d78035175500960328067007a11840128649059601d403984d7007e00b45908631067604fc285407580ca019c01e82cb19e1019e032803f17fe019c16584d719e23022033c03f00ca2ffc064803f00ca1fa406d8074804b019401f8025024a2ffa032c03300e2019c0a44051805e041a026cc05022e2ffa01ec025002e00f4026805100ca03240c9809f022e003c26d818306dd027e0648eb1013e0092032c0c908be0094032809f805a2c9c06a851880cb00fc22f82d308620e843338659048a11341ed8429066a009418a8317064a0d543dc80ad039212cc26d8daa80a300fc01e80251bfe00fc01280d51ba500f63f4803d01a2136c02881c30091014601f8025048a0ee465b8c13005a2c842e0852505c630641f4873f0052199433680ad0d2e18ec17582191a620cd411f8204807b00fc0128ba909ae01cc12280bf0a0200a41718cb719e2070c28e8baf176a15ec1f4848900460e4c04f402580a20b24679806500a200fc01280eb024a266400f8b21014e0aa40588053019e00f4188844d063d049602882c9022733c406440cf806a0b240ac80cf05da044c1cb81b0804b01441648cf100e6135c028861f015a00fc012825f164101960288649002e01940358125007e0b24678807307ee0b24172406580ca0142092c0510c9203ac01f80d3016237e208dc4090489014601f8c0f027a2eac65b8c1f0236281408881c9002e049456287b9064a014208dccb7007e303c2c681450236005a0a2c03f181e307c0428ac4827b051401fc03f02ae03866a280d0807f055c01f8061027a2eac070825882af04f44598071029302840a4807901d60a120a4c6fb05fd03866a283d0807f00bc163803f19e201ca01fc4d9027a32dc03082e3174e10745d780411a8a08fc147807301c22ab401f8983090612cc585413d996e0064182813d05e6096c1308db9089d04f6440803300320b1c09e8197012619f407e413d8066049209cc4d91751049609282b9181d049600c82c7027219f4591801f024904e6056801d024b040c4cd411b8596309c67882b8810b0ca4028c2b907820cc402880ad0fd6045c6138059036a0cac07784c304c604940d782a5003a05d43f7899a80a31fac187805102722c8a028c11b0a62014c08b82cf0736054c1c2808500a1046e298811a8273005c09c8b6f003e266c26d8bab09ae046e0398117013628141948053070a309c028816b055a055c1308e67023504e608b84710652048c00f8a050136266a098c02d180103f624380fc825f121c24d8c008243315c2e68c5a823b171c2b0410b8046269a082cac503fa300207ec02d1add03de0168c1e81e30ca4652860305d103760bc8c0500920d9c07e4047808e31aa06bc4d90081034626c80728193135c039c073015a032400b8029003a308c06689a280130024126407381ae308c0398c170046268c02a84db09fa2eca039c0c9002e035c6118c09058e034459580dd00e62ecc00c8d190166008c0cb89a281bb03dc5bb80f1141603445958055159a032400b80d71846302408f824f0046268c3be80b3186a10f406e80e105b1034606b80d081ef035c6118dbf01ae308c1ea8dd081e30cac5d985930091035e06b8b2b0192005c06681fe81bb10f4665810b0c2a185c22a8c1681af1ddc01a8c3500922ecc56680c9002e035c5bb8643087a186c1958a0b06ea332a06bc2c90eee00d40248bb30192005c066826903721354077852e81a300b461140c981a2032461a40d1806a308c0688bb300ba13f46e840d1819230d426d8c1700ef32dc03b40c998120e6c02e82cb01a2032461180290046003405689a30022099a068cc35022e0e4460b40c986ce155c0bd8bb280ef0fd419b888d042e00d40fd80ad040207a40008007058633e4197821f00ee0df40b9801d10e6266a057c49303ae07ba00bc0af002e2eb2057c0c9182202bc3d040c981a2005e00b8a0701e2304426b80c91859005e00b8c1109ae30b406b8c290f3a045c00a899d1c72307436280a681af035c0648a0681af00d460e879d1c710326078805f0372032456383cf133a05246158e39183a00d464f80d701b902be05780ad01ee267400f8b2500460acc60e40af81ee02ba078c01901e1005e00b80f1887203c407bc3091ae202640818bad09b230b40c380f399da15040db40f19c72307206ec06d0a4a148c6018c310e42082c61740d7865600c407f80d71c721a5400e8c1d164a1d14056815304d20e3414384231d46098c0ce835f0a5d035e2938c2d09ae08ac60840d58012345a042c08508e60cd4246811c814f007405640a58afa15cc15186be81370024651400f801e00240064093805202b2004c79d00120b1c03a80090b2602b413b841c812301240204075830a0962020c0bf175500261648041013602440048071177602fc08f81dd037e01d40788093014d002600481d7042a035c07880a68123026c0208091014a035406bc0a309a6002410a822301e2160c07b83830ae100260518009195217bc04740d5814a024404d80a30082002c00480d50926047c0dd82ba81ab)))) (q (q (ReplayFast.packedGroup 6 0x1c00180b3087237a2003c03f005a002c05980030872011c5d580d10d66001a005c1030165001e02380b300ea0e6c0b580b1016601d4202804d0016011c00180070e0a260a026c023008e000c0598439158a011c05b8073016202cc0268075073600fc07483c30286181c331879102d502de01f801f0016000c0598439008e00fc40a803f008e000c0598439018e36e416f802d133502c600580b3008e01d41cd803f018e2edc05889a70a9e0b7c10481968163011c01f80c70259002e02380b1020a02cc0268075007e002c01189a71ae20ee426c818b188a03e456840b1807e01d408283eb0166011c1cd8391002e11a405680b1008e01d41cd803f018e002c02481d7023e1ef4140825d016d041600180b30872011c03a839b007e309c1c88017080a37a2059c03f005a02ca070c0eb0ee902ce0238075022e303c01f80b30c3e048a059c04700ea045c60780eb1332007c01f404d807e01d4059839b00560132059c03f018e000c21c812f000610e4059807502ea028c6008bbb18a601c420140b3807e01d401980030736013421c813080eb011c01f8075016600b401a879e81a73ac44e340c38c2601ca059c4db016501d606180a300ea038406980f797b200cc60f40e1808e052460f40c3980a00cc5df807589b601d2059c0751d6202c602380d0814700b401f4075808e304c01f87c701ed011e015803f807e02cc0238075014600cc05880c318d60c0c30f8870818700bc05140b1814600cc023803f0166136c5df80d3045d028e03a8047007e02cc609834b0edd01d601f80b307221f1c023803f016601d40ef8075008e00fc059818880eb1f1c023803f016202cc0038179006e01d460f85b5180a146401480ad0122047c24980e1049e09ec390871304ca18e410886190146332c5044075808e00fc05987c709ea011c01f80b102f200dc3e38075018600bc33f40c380e21f1c023803f016612ac0fe844b064a09d424f4075808e00fc05987c709e1011e0018047087200fc0238075020a043406141058166045c019815b00e202c407580371026058408b803302b603ac038811708b220c431c802112a6057c4df40c380ea00fc08b80470066056c03880b10186041409f803682b710743bb82e6827f03ac08b8553022e03ac22c81170c86008430d8953080226fa082c047018603ac01f807501660582061c03f00ea011c05880b3054e030c01381f10759030e01f811700ea0a9c019804706ce0b9c058861f004e022e5258a2d13d207b45454075822e000c00380750e0a2ea203ac03f016601340238117009202ec09a8998808f045c0058047020a0574061817900ea2ffc09f8c1b19e2034203ac00b007e05740618049020a011c058800700ea005c0cf863902d200a4056811f092609ec26c80731a8a1ef413282af02b605f41a78e4f0116302a0b4c15d00ea005c0828047004605a20b5c391002d030e00180070e0a030a0b4c4b5129d030e0ae8169002e030c0828047022e00fc058800b000e2ab420e80bf1752067c0eb811f0c721354726824f195a01cc3668d451c9e09941a7815b0f8905a6023803f01660d2c20e807f017d023604684a30d05030e0ae803f016601345d380c3040e005a061c15d008e030c082415d805e011a0abcae70f7a2b92086c8cd0f66383c284807a820b011c0178117007e02c4001800716da041438287a8820b00fc059817907220b5c01f40c3818600fa03ac075007d030e059804d004612d44cb407581660e42023c117007e02c4059804717120e4401f80b1046a2dba023c117007e02cc03a8c4711fa0f246078033020e2f2421f825302be07f402386390c6a0eec1de861919561aac200859d0b3628642db859f18d2009c225810d0f560a541bf816880eb00fc059839100e9020620e807f00f101d601f80b10166001c1a5807517ae005c6298aeb00e207f42f48c8d0be6094c31c8619199601f450e407580ea0d2c005843d0102030c20e8bbb00f22acc145811f17c2093c38e824717ba1ef45ef40c380e20084061827318b9030e082843d018607f416c410580e22bd420284ae818701c412984b5095902065d58c01020a0124534856705b101d61a5841b00ea009c00b407589b2009c21e8c01020a01cc16c8d4504a6309a01fc075007e055a03ac075006605ea03ac075007e05740408075022e05aa040cb3d01d6258c010817a80eb00fc03a802f164101d601786e8807f020401f807505fe05ea03ac03f02ba0d2c20e80c31d6202ac03a8081004e290451d806b147d01d60bd8b25165e01d451c40c3807e0d2c20e80d1007e0d2c017841d0f8e1e2a040c03f005200bc0614075964e20ec596403f8006001c382807502f6060c0408003087202dc01f80ff02ba002c0018b4b169a1f4c202802106e5060e1cd80351d621e2c128417b83662c7a03ac2e3005e2c2c07e8075161605745928b2701a235142028b2e82bb05740bac003000e0e440fd85fc82df0d9c13586a3168505760ab815d022e05640d9803302d7136c128415d82ae2cf430f86211641056659b80351665055e01782e3000e03f459084db09fa0e7a0a4c7c71825051612a8c0f0a0201245d481c5133210f419581b91406190c00e861b015a152c1278332827f2ea40a8858d01fe00a4056811f0926075c13d8265053a1eea09ecc390782) (q (ReplayFast.packedGroup 6 0x154016858d00320cac08f81d71c9a099414b829d05361454287808f069e03ec6a7837907ca015c1134019800a010400b8007005202b4012851f12e2265c4d080e9018e196c02140158052001a002c007007e001400a82c700190056002800118261c14000876e800b0004003801916e601140008c130ede0004002803d000e0b8c020801500221ef46788029015a00b405c8b2680330004602800705c6006405480111be50066002803d000e000402080170126124c0d48047175e0cac67880191412003c56480f11825011e16e80458026146201fc055012500f60688073007a107402a84d7175202dc1b78006807b01cc00e802509ae39fc4cc40258046001a00ec007058e0b3c071400b8df60122003c00700160074023841c803b010400580eb002e01243bb80ad003a265c035847f01a1001e0058179004a0004020803f008a001c01e80a301590116000804100320324056801d01d6267a01fc2c9009d00f600e8045133d0096440803e80170194005803d1a8a019c1928065001603b45d58041004a003c562809f140a2dbc00b80690796185431a8713180101a60128b6f04a63002012c0650016027c0208001007a016401280ab058e0034009899b019e007c05c8b2280cf2b14032800b013e281402080170002307c01e806716de009400788e901560f942c8821307aa0aaa033c041002e10f4094833d01be195432d81a90bfe185c0348ccb0212093c041854b015901965628001183e010400b80a7140a0ca4042847116dd00f603984d7001600f402080170002307c0398067140a135c0058b6f087a2b14180881f05262eaa01ec22b00c90006000803501863ac401e80ad02ce03440378baa807b030c758807300020b341cd8055001a006426c803c818700d400080c3181d000601180c301ae0b346a480010c26124c03984d903722ea414789828003035c6a3852d0a4e01cc26c80010839030e16684d70185035e06b8eb100e5013e02780150019035e01a80d7059a135c071c029004602b402a8379001a00644cc4003800605ca06ec003039d03260018444818f000c0a040bd800602f205bc0030ef902d600182868167000c368409b8006026a058c0031a31021e00180e280ef000c1d940578006039a006c003001901060438041180a021c02080b1175e054406e807f015a015c16e404180823ac403b4041806a136c058841d008200ee249836d0076047a03bc07300ee04e4058c05d034213f40588eb100e6135c6e9800a816302cc39b808700ba06e40d08c1309ae01cc058817902aa0d7c07b8423012502ce043805d037206943828ac90342304c26b807309fa267c0888a090162003c0d1829902f22dcc05a87f7027604a40bf82b504fe1be40e884f902aa30dc2ef8c3309c203dc2e686c08163000c02e81a1010e09bc60981eb0191021e05880b3010e017460084fd10c502ce0bc805d034200fa043c003016205e43688011003200fc0438dd3181d021e001839b01621b440088179003200fc0b380ad00fe0b2c02e82f70166135c01180e900e6268408980870382003c4d284991bb902ce00180b10da200440bc8019007e266c00f81b300ba2b1417b8a0502ce02b41cd84d700e607ac0e0800f078e3772058c39b016201241b3807f015a05c41cd804900fe02b41b3805681630e6c20e807f04b102a6054804080af000c05b81668017002c607400f801e015c5db80b11102309a058c057176e003c081810a80af000c00782c700ae309c01480ad0162004c68c40b18166015e02b80b1001d015e0078057000603e41658023018e003202bc0f900ae024a07ccc2705a2003e0078c1a8163034400b80ab016103be02a817c80a70bc4029407d809e01f204bc035012d03a617180fc814b148c05240cf804207da026c033035500260018008806300cc36a400f89b62edc0078e7f134d003e26d8bb70046309c007804d1419003e018867901d2005c194805f059e008c6138035187200c426b8073003e2cbc154800f08fe2dec06780cb069e2b441f28313027a35ca074c0310046309c30f867881c3000c65940df9bc20c52063c013134d014e001805319e9003e0078a0d065211c4568400f8006003c61382c90c5619e46da87f8816f01743be40b38216309a058c06b181901d6095810e8097000c08a400f8052003c02580ac809b000c00a80450d8a19e2007c0030046003c4d3403f801600fc03a804d00060c3c1648db5006a028e26b819100e501d60058047007d013630f8016808f1ddc12c403f883a06e420e80ad007e00740018047002e1f2c02680ef134e000c3e5899710060d9c2fa82e1049e072c4d082c9098a06043de81f9134a07d42e6835a809b000c1b388030bea0a640ed82bd0f9600d44298147032a1a74704822901bd011e056830f006a03ac26b807302ca046c4d089a70632253a01fc003083a0b240278d108017001c001861f015a002c3e58d6280172ea41b38048800f000c00b803518260b8c0708b21000e2ffc0758999001610c421e886f16da049418f400b8006266401a8c13059200740568ac30016053c134834f16da1eac2fb865b00e605041db400b85c600d46098999003a0b0460a80ad183205145b68153019e0d3c6a683e5038e1f6a003c0030592013c126800d133200540ad813517fd000e051803f008e) (ReplayFast.packedGroup 6 0x2400c800100661cba00cc01b0032136c07b401989b60004019801917c20a341538bd68033000401989f9003200e45eb82cb0f7a229201cc00100660c3c19484d704362f7401c83e50a4615f432d802b014a083c26a82790ae62c4401b822307c10066000803300320a3426d841d13f22f7c5f0832904360f946ad80390426196c0638b5c803300640008033007d006600d80010066136c0404009800200cc5e484d918de00245c4805900e21cdc00c8475041a161c42640098002008400d8adf18d6000408380331792311c0af86390c3210040044045817a111a021c9ad016e3122020c033130a01c44d8403f89b62f5a01ac01b00fe0052014c0290839009602a81a3034e39340f7830d071900360eb800d0049006e007803f0036000401a84d90042034a00bc017138d00fe00d84db1d62006c01a8001004e13640b1803d18dd002650c8009136500f602a80b68077004c058401b800200bc00d40318d520c3404a401b806a0004019841d003600b62c98078803700040198035083a015400d8bc9003b02dc4c4401b859a0004019841d0736007401a89f9051a2f8403c802b04a202c424981a915660c3c16780f1003608d426b80dd17b900960eb80550b7e144200ec001005e00040198035003a2f5c26c8eb11915007600a8001006600ec20e82a7006a0fd41ac40198032136c0128001003a31b2012c01d000200640388015000a00cc01284db001e311c6348c7303fa21f40168c710962087401086251b9a009c59e89b307ca18e453f809b0c32084c50c8401006d00b600080330afa148c016821903e618e433587910772154411c8554805b129c2b8874f0761009600c84db004a00740078c46804b000400e801909b6014400c801d0002136c45e8019000a07f400084db09b2007400a8033001e31bc6a4852718e2087401085cd004e07cc4d98a7f0c6618e404d86970c1228642b283e500ee0e1c1dc8213196200da011c01502a6032c25980b5098e12e407a837701dd007600a80eb0032136c00e82c90002136401089b513761ef4035401d8c7a000200cc015000200cc17c80a100f203341424015800200cc00c801508390066000801d0c3e008c0d6801d0032009401e833702310096392835d0182115c34140198002007430f8023004a00b400c8cbf006100b602e8001054e171408e819a8033017400080250a42006400e861f004600b4019803d031a0cdc080840b05b613742ac819901aa090c0438442807b000400e861f004600c6017886c80330004153805d004a006400e861f004600b425f84b90336047401888030fee074c04682b50832188c11485591056110a018c001054e017425f819b023a078475e84f3097e161427380310ab20ac42724031800200cc1208198805b008c00e861f00021f340d64023803a008c30f8001059600b43de830a805b1f3430f8001005e223426c88990001008e26d8023004b025c00e861f001e0d62011c001000a007430f807b004631b4000861f111a008401789c4804701740fe8001054e008c4468ebd0862009410e802103e618cc31c86850c3219ac24f802f074624ac4e583ed0802259402d8976804b2234000800f06d5008e3ae8001043a07cc31986390d2e186445e8001043a00bc0838a19077e18442008b3d07ca084c5c4401d80460b4400e8023004a11fc008802989b2058a012c0050002008c01a82d100f6136c43881fd054e00a43198697004a08740108027150a2a2c045893f077e097c0b740299b9a00960138a888047003c26d88910001007642580008033130423340178f7a272200ac61f00f100460138000800b00040178004801b17bc1c64005800a0004019839909b600344468adf0c3e009c516400d801a001c4aa400d800200cc002807b05a2006c0594005800200cc1cc84db000a2b840078aeb013211aa002c005000200cc1cc800d00222be400a800115f601c457e8aed06a600b4551830f09b62b8c1638ad7004e19745188aa900aa038405b80b8802b049c56b4011800200cc1cc800d0022005426d84d9002e00040198399001a01ac00c802f15e500660008033073200340358011002a10ec26d8885039a2b7c5178055016e12ba00bc43b15ba2b4c56d88850962073456a8a9f056628aa00ac4db000201c4574814b09a100460008033073200340078aef00d62b62007c02f00010036000802f000200cc1cc84d9000200cc1cc800b89b6002c57880ab15bd002e26d855b00020b240ab80990156158a003c021000100167588035000200cc1cc84d910f500060008005000e00a401180ad001a017c005898301d202bc024400b800e00a40568001000a016405b801117520124005800e802300043228007005202b4000800500b20b8c05486fb001f047c0eb8257013900360038029015a00040028059001a026c05b8088801b001c01180011306249c02588768003001402c80070002008c018803d0fde00440028059000e00a4016800d015a089c21181530169000602f801d007a00040208015032202b2002c041007a005c002800f065600741e74017808200f4002800f000e0b8c06d8090800b0004002803d000e0b8c02080170b1a00a4056802d00aa0064048811f03ae39341328297053a0a6c28a834f1a9e0f9402b82270f7a164200cc0050082005c0038029015a))) (q (q (ReplayFast.packedGroup 5 0x1d945f34015800200cc20e80bf023e093c21d8015155e26145868bc30786120c29e8ea8802b0004019841d017e047c127875315362c643b3880680270004019800702b60062001c001006600a40018013002a2e145e2807118ce007c01a8c61004e1a6400240278036000402c80b7006a00cc5e28071058e0b8c08780b901c9007e00a80030002009c53e4015803e0052006c055016e003200fc003000200cc00f841d01421ddc5fa401f801203ac001800100d61e02009c01b000600040198c6517e20054004806b1931000e00d8029003e004c5c1801b0002211c00d800100662efc01a84d918c600e417187771aea0dc41b082fd0056000c0ac4039803600040198bbf017a00d403882c70056036459b401f806e005401f8013007200a4000807100761a6426c813318be33b417d801f166a000c15482ed05de0f5c2a084a50f1e05da01fc013002a03ac3bb86c3000100ee0a5800080730004019841d01422d6401a8bc1177a1bec3bb811f03ae2f1c002824f087635441f4842c802700a40008033006e004c20e80a1046a015405b802f0042013402580050922263a01bc001005b002400c4013800201c410e8029058e00bc010804b000a0024035806d01d6255c0ea862913aa004c029839d07ca273c0b686328053001c0008033005e0084002800902b603ac014806b135100a60038459000100960038c4f00d631ea00ac019000100261b38014800f0024000803309b6107405f800504660004019800709b600241d74023802a03aa004c2cf000200cc26d841d0eee00bc004401d80e2052a00cc02f0009005e03886990295000e6b882fb055235d41a2814d00060c441bd40138036032c27f84e2800b000400482c70052005400280211382004c058848e800b002400c8005080a00240028029000200540198019003a01c425a803707aa01141ef8a92800b007400080710d9e00040048005002e01f423d4017800a0004004807508f500160148001001200540198019003a001401281ed006e07f426c82c7004618e46e68021002d008e000866b1ca610bc24383e50045009600d801d09b200040048029000a00540388019058e00cc62e8c5718a6316421d87bd18b6048425881cd166629e40708055016e284401280b903a600dc031813b0bbe04a43e74029801200a4000801d00e20b1c016811f03ae10dc09b87ba805b00040108009005200b40138940805b35c418480f2801b03840064029800200cc0168027005100b60008009003a015405b8894803b00040198009083a015400e40198036000400482c70042270c01d846e8013006400480010066136c016841c8033) (ReplayFast.packedGroup 4 0x3c002802508fe008407589ba80170004016800d00060024007800500261364008806b001607f40f140118002000c009801101fe01f4235800d0006002400081ed0901004e0078005003a0002008c001002202ec00c40118002008c00c400d800e0004019800d083a2ee402a80b70a8d003600080710022003400c8003001210f400087350295003600080190002003400a4011802e00360068007000200bc0108005092a00d4099400d80aa00040048007016e00d40178021000a010434c80428013006c000800d0012004453d8055016e122a004c01b0002004c004803508dd004e0008033002608dc00c401380360004006802103aa00f44e6400d800200640038001006600241814003801e0014004800d09b2003c002801301d6007c00180070511007e00780050006000400380130c3e03ac6e784d90019000e000801908fe000a00bc001000e215a009c0010032006c000800d000600cc0048013002e08dc26c847f192d005e001847f003600340098800802b00240ea4013800200340048013000603ac055851a8027003400b8000801b000c0008033083a015400980b7001a0014353804c801b006c0008033083a015405b80bf00c2003405580c5000200cc00f8015178e2afc58e876517f5007e0008033083a00d45de8ab51626)) (q (ReplayFast.packedGroup 2 0x3ac6be4003801a000c0058007000200cc007803717960a345ea8253001210f420e80550eee047c24981d7000a09ec3a98b0f0062031c1a7865b0f55003e0008019000200cc00580a1083a015405b87770509002e01b800b001a001c000800f0ab600bc010800501d601ac4da400f800e00dc005800109b2) (ReplayFast.packedGroup 0 0x200cc003800b006e003c00180bf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24511 : (runProg 6 (evenMask 217) (s24511,get4 s24511 0) p24511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h83 h85 h89 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24511 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,(R (R Z6960 u83 83) u89 89),Z1317,Z1317⟩,⟨Z2231,(R (R Z7579 u83 83) u89 89),Z2231,Z2231⟩,Z3376⟩,⟨⟨Z300,(R Z6178 u74 74),Z300,Z300⟩,⟨(R u96 Z1556 96),Z7129,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),Z7751,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3763⟩,⟨⟨Z621,Z6542,Z621,Z621⟩,⟨(R u116 Z1852 116),Z7293,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2787,Z4756⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6792,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u48 Z2045 48),(R Z7436 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u116 Z3086 116),Z5071⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5687,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1380,Z7006,Z1380,Z1380⟩,⟨(R u112 Z2274 112),(R Z7601 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3462⟩,⟨⟨Z379,Z6258,Z379,Z379⟩,⟨(R u96 Z1604 96),(R Z7179 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2430 112),Z3861⟩,⟨⟨Z668,Z6713,Z668,Z668⟩,⟨(R Z1922 u117 117),(R Z7322 u83 83),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u118 (R u116 Z2879 116) 118),Z4838⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6814 u83 83),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7461,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3137,Z5126⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5966,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1450 96),Z7060,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R Z7630 u83 83),Z2315,Z2315⟩,Z3595⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6338,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1654 96),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2478 112),Z3881⟩,⟨⟨Z724,Z6739,Z724,Z724⟩,⟨(R u118 Z1962 118),Z7355,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2975,Z4916⟩,⟨⟨Z1133,Z6848,Z1133,Z1133⟩,⟨Z2145,(R Z7518 u89 89),Z2145,Z2145⟩,(R u118 Z3189 118),Z5160⟩⟩,⟨⟨⟨Z261,Z6046,Z261,Z261⟩,⟨Z1508,Z7093,Z1508,Z1508⟩,⟨Z2341,(R Z7710 u89 89),Z2341,Z2341⟩,Z3672⟩,⟨⟨(R Z560 u67 67),(R Z6410 u83 83),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1763 u114 114),(R Z7249 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u116 Z2673 116),Z4464⟩,⟨⟨Z773,(R Z6768 u89 89),Z773,Z773⟩,⟨Z2010,Z7404,Z2010,Z2010⟩,(R (R Z3020 u51 51) u57 57),Z5001⟩,⟨⟨(R u32 Z1218 32),Z6883,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2187 u74 74),Z7538,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3260,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5483,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1348,(R Z6964 u83 83),Z1348,Z1348⟩,⟨Z2235,(R (R Z7585 u83 83) u89 89),Z2235,Z2235⟩,Z3418⟩,⟨⟨Z330,(R Z6194 u74 74),Z330,Z330⟩,⟨(R u96 Z1560 96),Z7135,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),Z7769,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3824⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6566,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u116 Z1860 116),Z7304,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2823,Z4761⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6797,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u112 Z2061 112),Z7444,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3094,Z5083⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5727,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7040 u74 74) u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R Z7605 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3500⟩,⟨⟨Z401,Z6282,Z401,Z401⟩,⟨(R u96 Z1608 96),(R Z7195 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2434 112),Z3868⟩,⟨⟨Z676,Z6721,Z676,Z676⟩,⟨Z1931,(R Z7328 u83 83),Z1931,Z1931⟩,(R u113 Z2930 113),Z4846⟩,⟨⟨Z1095,(R Z6829 u89 89),Z1095,Z1095⟩,⟨Z2115,(R Z7491 u83 83),Z2115,Z2115⟩,Z3147,Z5133⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z5980 u83 83),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1457 96),(R Z7069 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2329,(R Z7689 u89 89),Z2329,Z2329⟩,Z3617⟩,⟨⟨(R u3 Z517 3),(R Z6358 u89 89),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7220 u74 74) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2482 112),Z4124⟩,⟨⟨Z740,Z6747,Z740,Z740⟩,⟨(R u118 Z1969 118),Z7361,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2984,Z4928⟩,⟨⟨(R u118 Z1140 118),Z6854,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2162,Z7522,Z2162,Z2162⟩,Z3207,Z5183⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6062,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1521 32),(R Z7098 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,Z7733,Z2345,Z2345⟩,Z3703⟩,⟨⟨Z567,(R Z6416 u83 83),Z567,Z567⟩,⟨Z1796,(R Z7256 u74 74),Z1796,Z1796⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4536⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6772,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2016,Z7410,Z2016,Z2016⟩,Z3032,Z5016⟩,⟨⟨(R u96 Z1235 96),Z6891,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2203,Z7544,Z2203,Z2203⟩,(R u48 (R u32 Z3280 32) 48),Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6983 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2239,(R Z7589 u83 83),Z2239,Z2239⟩,Z3437⟩,⟨⟨(R Z348 u67 67),(R Z6222 u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1578 32),Z7142,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z7780,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3830⟩,⟨⟨Z651,Z6594,Z651,Z651⟩,⟨(R (R Z1892 u33 33) u53 53),Z7311,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R (R Z2836 u115 115) u117 117),Z4773⟩,⟨⟨(R u116 Z1028 116),Z6803,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u112 Z2070 112),Z7450,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109,Z5100⟩⟩,⟨⟨⟨Z141,Z5745,Z141,Z141⟩,⟨(R u32 Z1414 32),(R Z7046 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,(R Z7611 u83 83),Z2295,Z2295⟩,Z3553⟩,⟨⟨(R u65 Z443 65),(R Z6298 u83 83),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1645 96),(R Z7205 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2457 48),Z3872⟩,⟨⟨Z680,Z6729,Z680,Z680⟩,⟨(R u118 Z1953 118),(R Z7343 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2946,Z4862⟩,⟨⟨(R u85 Z1124 85),(R Z6838 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2131,(R Z7497 u83 83),Z2131,Z2131⟩,(R Z3155 u117 117),Z5139⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1476,(R Z7082 u83 83),Z1476,Z1476⟩,⟨Z2333,(R Z7696 u89 89),Z2333,Z2333⟩,Z3639⟩,⟨⟨(R u3 Z530 3),Z6370,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u50 Z1724 50),(R (R Z7226 u74 74) u83 83),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u112 Z2487 112),Z4172⟩,⟨⟨Z749,(R (R Z6753 u74 74) u89 89),Z749,Z749⟩,⟨Z1980,Z7369,Z1980,Z1980⟩,(R Z2993 u114 114),Z4980⟩,⟨⟨(R u85 Z1178 85),Z6860,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2168,Z7528,Z2168,Z2168⟩,Z3234,Z5203⟩⟩,⟨⟨⟨Z290,Z6106,Z290,Z290⟩,⟨(R u32 Z1532 32),(R Z7104 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z7739,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3710⟩,⟨⟨Z599,(R Z6494 u89 89),Z599,Z599⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7262 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u118 Z2775 118),Z4664⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6780 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2021,(R Z7415 u83 83),Z2021,Z2021⟩,(R Z3047 u115 115),Z5060⟩,⟨⟨(R u96 Z1247 96),(R Z6919 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,Z7550,Z2217,Z2217⟩,(R u112 (R u96 Z3306 96) 112),Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,Z6992,Z1360,Z1360⟩,⟨(R u48 Z2260 48),(R Z7595 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3447⟩,⟨⟨Z357,Z6238,Z357,Z357⟩,⟨(R u96 Z1600 96),Z7171,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),Z7801,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3854⟩,⟨⟨Z660,Z6646,Z660,Z660⟩,⟨Z1899,Z7317,Z1899,Z1899⟩,(R Z2865 u52 52),Z4828⟩,⟨⟨(R u116 Z1035 116),(R Z6808 u83 83),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u112 Z2076 112),Z7454,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3128 u57 57),Z5117⟩⟩,⟨⟨⟨Z159,Z5831,Z159,Z159⟩,⟨(R u96 Z1440 96),(R Z7055 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R Z7617 u83 83),Z2311,Z2311⟩,Z3560⟩,⟨⟨Z471,Z6318,Z471,Z471⟩,⟨(R u96 Z1650 96),(R Z7211 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2473 112),Z3876⟩,⟨⟨Z706,Z6734,Z706,Z706⟩,⟨Z1957,(R Z7350 u89 89),Z1957,Z1957⟩,(R u50 Z2961 50),Z4908⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z6844,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2136,(R Z7512 u89 89),Z2136,Z2136⟩,(R Z3179 u54 54),Z5145⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z6026,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1501 85),Z7087,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2337,(R Z7702 u89 89),Z2337,Z2337⟩,Z3665⟩,⟨⟨Z551,Z6394,Z551,Z551⟩,⟨Z1756,(R (R Z7244 u74 74) u89 89),Z1756,Z1756⟩,(R u50 (R u49 Z2531 49) 50),Z4236⟩,⟨⟨Z765,(R Z6757 u74 74),Z765,Z765⟩,⟨Z1993,(R Z7400 u89 89),Z1993,Z1993⟩,(R Z2998 u114 114),Z4989⟩,⟨⟨Z1194,Z6866,Z1194,Z1194⟩,⟨Z2183,Z7532,Z2183,Z2183⟩,Z3252,Z5236⟩⟩,⟨⟨⟨Z296,Z6130,Z296,Z296⟩,⟨(R u96 Z1546 96),(R Z7119 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z7745,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3759⟩,⟨⟨(R Z613 u74 74),(R Z6522 u89 89),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1846,(R Z7274 u74 74),Z1846,Z1846⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4741⟩,⟨⟨Z883,Z6785,Z883,Z883⟩,⟨Z2025,(R Z7421 u83 83),Z2025,Z2025⟩,Z3055,Z5066⟩,⟨⟨Z1307,Z6950,Z1307,Z1307⟩,⟨Z2225,Z7564,Z2225,Z2225⟩,Z3335,Z5342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,(R Z6961 u83 83),Z1327,Z1327⟩,⟨Z2232,(R (R Z7580 u83 83) u89 89),Z2232,Z2232⟩,Z3380⟩,⟨⟨(R u3 Z305 3),(R Z6180 u74 74),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1557 96),Z7130,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z7752,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3764⟩,⟨⟨Z622,Z6554,Z622,Z622⟩,⟨(R u116 Z1854 116),Z7297,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2809 u51 51) u53 53),Z4757⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6793 u83 83),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u48 Z2048 48),(R Z7437 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u116 Z3087 116),Z5072⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5712,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1396,Z7013,Z1396,Z1396⟩,⟨(R u112 Z2275 112),(R Z7602 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3463⟩,⟨⟨Z380,Z6262,Z380,Z380⟩,⟨(R u96 Z1605 96),(R Z7181 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2431 112),Z3862⟩,⟨⟨Z669,Z6715,Z669,Z669⟩,⟨(R Z1923 u117 117),(R Z7323 u83 83),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u113 Z2921 113),Z4839⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R Z6815 u83 83),(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7465,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3138,Z5127⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5970,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1451 96),Z7061,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,(R Z7631 u83 83),Z2326,Z2326⟩,Z3613⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6342,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1655 96),(R (R Z7217 u74 74) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2479 112),Z3882⟩,⟨⟨Z735,Z6740,Z735,Z735⟩,⟨(R u118 Z1966 118),Z7358,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2976,Z4924⟩,⟨⟨(R u118 Z1134 118),Z6849,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2146,(R Z7519 u89 89),Z2146,Z2146⟩,Z3194,Z5165⟩⟩,⟨⟨⟨Z262,Z6048,Z262,Z262⟩,⟨(R u85 Z1512 85),Z7094,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2342,(R Z7715 u89 89),Z2342,Z2342⟩,Z3697⟩,⟨⟨(R Z562 u67 67),(R Z6413 u83 83),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1765,(R Z7250 u74 74),Z1765,Z1765⟩,(R u116 Z2674 116),Z4468⟩,⟨⟨Z774,Z6769,Z774,Z774⟩,⟨Z2013,Z7407,Z2013,Z2013⟩,(R (R Z3023 u51 51) u57 57),Z5007⟩,⟨⟨(R u32 Z1221 32),Z6887,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2188 u74 74),Z7539,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3261,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1351,(R Z6968 u83 83),Z1351,Z1351⟩,⟨Z2236,(R (R Z7586 u83 83) u89 89),Z2236,Z2236⟩,Z3420⟩,⟨⟨Z336,(R Z6198 u74 74),Z336,Z336⟩,⟨(R u32 Z1573 32),Z7136,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z7773,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3825⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6570,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u116 Z1863 116),(R Z7307 u83 83),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2833,Z4763⟩,⟨⟨Z989,Z6798,Z989,Z989⟩,⟨(R u112 Z2064 112),Z7445,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3101,Z5090⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5733,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1409 u89 89),(R (R Z7042 u74 74) u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7608 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3512⟩,⟨⟨Z403,Z6286,Z403,Z403⟩,⟨(R u32 Z1642 32),(R Z7201 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2435 112),Z3869⟩,⟨⟨Z677,Z6722,Z677,Z677⟩,⟨(R Z1948 u54 54),(R Z7329 u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u113 Z2933 113),Z4848⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z6830 u89 89),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2116,(R Z7492 u83 83),Z2116,Z2116⟩,Z3150,Z5134⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5986 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1458 96),Z7072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2330,(R Z7690 u89 89),Z2330,Z2330⟩,Z3618⟩,⟨⟨Z519,Z6362,Z519,Z519⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7223 u74 74) u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2483 112),Z4144⟩,⟨⟨Z745,(R Z6749 u74 74),Z745,Z745⟩,⟨(R u118 Z1970 118),Z7362,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2985,Z4930⟩,⟨⟨Z1148,Z6855,Z1148,Z1148⟩,⟨Z2164,Z7523,Z2164,Z2164⟩,Z3211,Z5184⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6066,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1522 32),(R Z7099 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2346,Z7734,Z2346,Z2346⟩,Z3704⟩,⟨⟨Z588,(R Z6418 u83 83),Z588,Z588⟩,⟨(R Z1812 u115 115),(R Z7257 u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6776,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2018,(R (R Z7412 u83 83) u89 89),Z2018,Z2018⟩,Z3041,Z5029⟩,⟨⟨(R u96 Z1236 96),Z6892,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2204,Z7545,Z2204,Z2204⟩,(R u48 (R u32 Z3283 32) 48),Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5603,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6988 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2240,(R Z7590 u83 83),Z2240,Z2240⟩,Z3439⟩,⟨⟨(R Z349 u67 67),(R Z6226 u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1579 32),Z7144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),Z7781,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3831⟩,⟨⟨Z652,Z6602,Z652,Z652⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7312,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2838 u115 115),Z4774⟩,⟨⟨Z1029,Z6804,Z1029,Z1029⟩,⟨(R u112 Z2071 112),Z7451,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3115,Z5101⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5746,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1425 32),(R Z7050 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2300,(R Z7614 u83 83),Z2300,Z2300⟩,Z3555⟩,⟨⟨(R u65 Z447 65),(R Z6306 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1646 96),(R Z7206 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2458 48),Z3873⟩,⟨⟨Z681,Z6730,Z681,Z681⟩,⟨Z1954,(R Z7344 u89 89),Z1954,Z1954⟩,(R u50 Z2957 50),Z4863⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z6839,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2133,(R Z7498 u83 83),Z2133,Z2133⟩,(R Z3156 u117 117),Z5141⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6014,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1485,(R Z7084 u89 89),Z1485,Z1485⟩,⟨Z2334,(R Z7697 u89 89),Z2334,Z2334⟩,Z3644⟩,⟨⟨Z542,Z6374,Z542,Z542⟩,⟨(R u50 Z1729 50),(R (R Z7238 u74 74) u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u113 Z2518 113),Z4208⟩,⟨⟨Z761,(R Z6754 u74 74),Z761,Z761⟩,⟨Z1989,Z7381,Z1989,Z1989⟩,(R Z2994 u114 114),Z4981⟩,⟨⟨(R u85 Z1188 85),Z6861,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,Z7529,Z2170,Z2170⟩,Z3235,Z5210⟩⟩,⟨⟨⟨Z292,Z6110,Z292,Z292⟩,⟨(R u32 Z1533 32),(R Z7105 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),Z7740,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3715⟩,⟨⟨Z600,(R Z6498 u89 89),Z600,Z600⟩,⟨Z1818,(R Z7263 u74 74),Z1818,Z1818⟩,(R u118 Z2776 118),Z4676⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6782 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2022,(R Z7416 u83 83),Z2022,Z2022⟩,(R Z3049 u115 115),Z5061⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6946 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2219,Z7551,Z2219,Z2219⟩,(R u112 (R u96 Z3309 96) 112),Z5304⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5636,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1374,Z7000,Z1374,Z1374⟩,⟨(R u48 Z2261 48),(R Z7596 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3449⟩,⟨⟨Z366,(R Z6242 u83 83),Z366,Z366⟩,⟨(R u96 Z1601 96),(R Z7174 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z7816,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3856⟩,⟨⟨Z665,Z6690,Z665,Z665⟩,⟨(R Z1918 u117 117),Z7318,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R (R Z2866 u52 52) u54 54),Z4831⟩,⟨⟨(R Z1036 u83 83),(R Z6809 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2083,Z7458,Z2083,Z2083⟩,(R (R Z3130 u53 53) u57 57),Z5120⟩⟩,⟨⟨⟨Z161,Z5895,Z161,Z161⟩,⟨(R u96 Z1444 96),(R Z7057 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z7627 u83 83),Z2312,Z2312⟩,Z3561⟩,⟨⟨Z472,Z6322,Z472,Z472⟩,⟨(R u96 Z1651 96),(R Z7212 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2474 112),Z3877⟩,⟨⟨(R Z718 u74 74),(R Z6735 u83 83),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u118 Z1958 118),(R Z7351 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u50 Z2963 50),Z4909⟩,⟨⟨(R u85 Z1129 85),Z6845,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2140,(R Z7513 u89 89),Z2140,Z2140⟩,(R Z3180 u54 54),Z5146⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6034 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1502,Z7088,Z1502,Z1502⟩,⟨Z2338,(R Z7703 u89 89),Z2338,Z2338⟩,Z3666⟩,⟨⟨Z554,Z6398,Z554,Z554⟩,⟨(R Z1759 u114 114),(R (R Z7245 u74 74) u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u50 (R u49 Z2532 49) 50),Z4444⟩,⟨⟨Z767,(R Z6761 u74 74),Z767,Z767⟩,⟨Z2004,Z7401,Z2004,Z2004⟩,Z2999,Z4992⟩,⟨⟨(R Z1199 u83 83),Z6867,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z2184 u74 74),Z7535,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3253,Z5240⟩⟩,⟨⟨⟨Z297,Z6158,Z297,Z297⟩,⟨(R u96 Z1547 96),(R Z7121 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z7746,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3760⟩,⟨⟨(R Z614 u74 74),Z6534,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u116 Z1847 116),(R Z7276 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4744⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6786,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2027,(R Z7422 u83 83),Z2027,Z2027⟩,(R Z3078 u52 52),Z5068⟩,⟨⟨Z1313,Z6952,Z1313,Z1313⟩,⟨Z2226,Z7565,Z2226,Z2226⟩,Z3337,Z5353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5451,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,(R Z6962 u83 83),Z1330,Z1330⟩,⟨Z2233,(R (R Z7581 u83 83) u89 89),Z2233,Z2233⟩,Z3397⟩,⟨⟨Z308,(R (R Z6182 u74 74) u83 83),Z308,Z308⟩,⟨(R u96 Z1558 96),Z7133,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),Z7753,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3820⟩,⟨⟨Z628,Z6558,Z628,Z628⟩,⟨(R u116 Z1856 116),Z7298,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z2813 u51 51) u53 53),Z4758⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6795 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u48 Z2050 48),(R Z7442 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u116 Z3092 116),Z5077⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5720,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1405,Z7014,Z1405,Z1405⟩,⟨(R u112 Z2279 112),(R Z7603 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3465⟩,⟨⟨Z386,Z6266,Z386,Z386⟩,⟨(R u96 Z1606 96),(R Z7188 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2432 112),Z3863⟩,⟨⟨Z670,Z6716,Z670,Z670⟩,⟨Z1924,(R Z7324 u83 83),Z1924,Z1924⟩,(R u113 Z2924 113),Z4840⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R Z6816 u83 83),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z2110,Z7487,Z2110,Z2110⟩,Z3141,Z5129⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5974,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1452 96),Z7065,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R Z7632 u83 83),Z2327,Z2327⟩,Z3615⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6346,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z7218 u74 74) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2480 112),Z3884⟩,⟨⟨Z737,Z6741,Z737,Z737⟩,⟨(R u118 Z1967 118),Z7359,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2978,Z4926⟩,⟨⟨Z1138,Z6852,Z1138,Z1138⟩,⟨Z2156,(R Z7520 u89 89),Z2156,Z2156⟩,(R u118 Z3201 118),Z5167⟩⟩,⟨⟨⟨Z263,(R Z6050 u83 83),Z263,Z263⟩,⟨(R Z1515 u89 89),(R (R Z7096 u83 83) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2343,(R Z7716 u89 89),Z2343,Z2343⟩,Z3699⟩,⟨⟨(R Z563 u67 67),(R Z6414 u83 83),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u3 Z1783 3),(R Z7254 u74 74),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4492⟩,⟨⟨Z775,Z6770,Z775,Z775⟩,⟨Z2014,Z7408,Z2014,Z2014⟩,(R (R Z3025 u51 51) u57 57),Z5014⟩,⟨⟨(R u96 Z1229 96),(R Z6888 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,Z7542,Z2189,Z2189⟩,Z3262,Z5263⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5516,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6970 u83 83),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2237,(R (R Z7587 u83 83) u89 89),Z2237,Z2237⟩,Z3432⟩,⟨⟨Z346,(R Z6202 u74 74),Z346,Z346⟩,⟨(R u32 Z1575 32),Z7137,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z7775,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3827⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6574,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1866,(R Z7309 u89 89),Z1866,Z1866⟩,(R (R Z2834 u115 115) u117 117),Z4767⟩,⟨⟨(R Z1015 u52 52),Z6799,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2065 112),Z7446,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3105,Z5091⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5743,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7043 u74 74),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7609 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3528⟩,⟨⟨Z404,Z6290,Z404,Z404⟩,⟨(R u96 Z1643 96),(R (R Z7202 u74 74) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2436 112),Z3870⟩,⟨⟨Z678,Z6723,Z678,Z678⟩,⟨(R Z1950 u54 54),(R Z7330 u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u113 Z2936 113),Z4854⟩,⟨⟨(R Z1121 u54 54),(R Z6831 u89 89),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2121,(R Z7493 u83 83),Z2121,Z2121⟩,(R Z3152 u117 117),Z5135⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5990,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1463,Z7073,Z1463,Z1463⟩,⟨Z2331,(R Z7694 u89 89),Z2331,Z2331⟩,Z3619⟩,⟨⟨(R u3 Z520 3),Z6364,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7224 u74 74) u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2484 112),Z4148⟩,⟨⟨Z746,(R Z6750 u74 74),Z746,Z746⟩,⟨Z1972,Z7363,Z1972,Z1972⟩,Z2988,Z4932⟩,⟨⟨Z1167,Z6856,Z1167,Z1167⟩,⟨Z2165,Z7524,Z2165,Z2165⟩,Z3222,Z5185⟩⟩,⟨⟨⟨Z276,Z6090,Z276,Z276⟩,⟨(R u32 Z1523 32),(R Z7100 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,Z7737,Z2347,Z2347⟩,Z3706⟩,⟨⟨Z590,(R Z6422 u83 83),Z590,Z590⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7258 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u116 (R Z2680 u114 114) 116),Z4652⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6778,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2019,(R Z7413 u83 83),Z2019,Z2019⟩,Z3044,Z5057⟩,⟨⟨(R u96 Z1238 96),Z6898,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2205,Z7548,Z2205,Z2205⟩,(R u48 (R u32 Z3284 32) 48),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5625,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6989 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2241,(R Z7593 u83 83),Z2241,Z2241⟩,Z3445⟩,⟨⟨(R Z352 u67 67),(R Z6230 u74 74),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1582 32),Z7149,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),Z7795,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3832⟩,⟨⟨Z654,Z6618,Z654,Z654⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7313,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2839 u115 115) u117 117),Z4779⟩,⟨⟨(R u116 Z1030 116),Z6805,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2073 112),Z7452,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3121,Z5108⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5791,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u32 Z1430 32),Z7053,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z7615 u83 83),Z2305,Z2305⟩,Z3557⟩,⟨⟨(R u65 Z450 65),Z6310,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1648 96),(R Z7207 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2471 48),Z3874⟩,⟨⟨Z694,(R Z6731 u74 74),Z694,Z694⟩,⟨Z1955,(R Z7345 u89 89),Z1955,Z1955⟩,Z2958,Z4878⟩,⟨⟨(R u85 Z1126 85),Z6840,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2134,(R Z7499 u83 83),Z2134,Z2134⟩,(R Z3157 u117 117),Z5143⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z6018,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R Z1490 u21 21),Z7085,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2335,(R Z7698 u89 89),Z2335,Z2335⟩,Z3661⟩,⟨⟨Z545,Z6390,Z545,Z545⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7239 u74 74) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z4212⟩,⟨⟨Z762,(R Z6755 u74 74),Z762,Z762⟩,⟨Z1990,Z7395,Z1990,Z1990⟩,(R Z2996 u114 114),Z4984⟩,⟨⟨(R u85 Z1189 85),Z6862,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2176,Z7530,Z2176,Z2176⟩,Z3248,Z5211⟩⟩,⟨⟨⟨Z294,Z6114,Z294,Z294⟩,⟨(R u32 Z1534 32),(R Z7106 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z7741,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3756⟩,⟨⟨Z601,(R Z6502 u89 89),Z601,Z601⟩,⟨Z1822,(R Z7264 u74 74),Z1822,Z1822⟩,(R u118 Z2780 118),Z4680⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6783,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2023,(R Z7419 u83 83),Z2023,Z2023⟩,(R Z3051 u115 115),Z5062⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6948 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2223,Z7562,Z2223,Z2223⟩,(R u112 (R u96 Z3310 96) 112),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5658,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1375,Z7001,Z1375,Z1375⟩,⟨(R u112 Z2269 112),(R Z7597 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3456⟩,⟨⟨Z377,(R Z6250 u89 89),Z377,Z377⟩,⟨(R u96 Z1602 96),(R (R Z7175 u74 74) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),Z7817,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3859⟩,⟨⟨Z666,Z6702,Z666,Z666⟩,⟨Z1919,Z7319,Z1919,Z1919⟩,(R u118 (R u116 Z2867 116) 118),Z4833⟩,⟨⟨(R u85 Z1070 85),(R Z6810 u83 83),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7459,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57),Z5122⟩⟩,⟨⟨⟨Z180,Z5954,Z180,Z180⟩,⟨(R u96 Z1445 96),Z7058,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7628 u83 83),Z2313,Z2313⟩,Z3564⟩,⟨⟨Z475,Z6324,Z475,Z475⟩,⟨(R u96 Z1652 96),(R Z7213 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2476 112),Z3878⟩,⟨⟨(R Z720 u74 74),(R Z6737 u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1959,Z7353,Z1959,Z1959⟩,(R u50 Z2964 50),Z4910⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z6846,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2143,(R Z7514 u89 89),Z2143,Z2143⟩,(R Z3182 u54 54),Z5147⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z6038,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1506 85),Z7091,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2339,(R Z7704 u89 89),Z2339,Z2339⟩,Z3668⟩,⟨⟨Z557,Z6400,Z557,Z557⟩,⟨(R Z1761 u114 114),(R (R Z7246 u74 74) u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u116 Z2671 116),Z4452⟩,⟨⟨Z768,Z6765,Z768,Z768⟩,⟨Z2007,Z7402,Z2007,Z2007⟩,Z3005,Z4993⟩,⟨⟨(R u32 Z1215 32),Z6868,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2185 u74 74),Z7536,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3258,Z5242⟩⟩,⟨⟨⟨Z298,(R Z6170 u74 74),Z298,Z298⟩,⟨(R u96 Z1548 96),(R Z7126 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z7747,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3761⟩,⟨⟨(R Z617 u74 74),Z6535,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1848,(R Z7277 u74 74),Z1848,Z1848⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4751⟩,⟨⟨Z920,Z6790,Z920,Z920⟩,⟨Z2028,(R Z7434 u89 89),Z2028,Z2028⟩,(R u116 Z3080 116),Z5069⟩,⟨⟨Z1315,Z6957,Z1315,Z1315⟩,⟨Z2229,Z7566,Z2229,Z2229⟩,Z3339,Z5368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5459,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1333,(R Z6963 u83 83),Z1333,Z1333⟩,⟨Z2234,(R (R Z7584 u83 83) u89 89),Z2234,Z2234⟩,Z3412⟩,⟨⟨(R u3 Z318 3),(R (R Z6190 u74 74) u89 89),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1559 96),Z7134,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),Z7768,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3823⟩,⟨⟨Z634,Z6560,Z634,Z634⟩,⟨(R u116 Z1858 116),Z7300,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2822,Z4760⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6796,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u112 Z2058 112),(R Z7443 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u116 Z3093 116),Z5078⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5723,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7039 u74 74),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),(R Z7604 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3488⟩,⟨⟨Z392,Z6278,Z392,Z392⟩,⟨(R u96 Z1607 96),(R Z7193 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2433 112),Z3866⟩,⟨⟨Z671,(R Z6718 u83 83),Z671,Z671⟩,⟨Z1928,(R Z7325 u83 83),Z1928,Z1928⟩,(R u113 Z2927 113),Z4844⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R Z6817 u83 83),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z2112,(R (R Z7490 u83 83) u89 89),Z2112,Z2112⟩,Z3144,Z5132⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z5978 u83 83),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1456 96),Z7068,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2328,(R Z7688 u89 89),Z2328,Z2328⟩,Z3616⟩,⟨⟨Z512,(R Z6350 u83 83),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7219 u74 74) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2481 112),Z4028⟩,⟨⟨Z739,Z6745,Z739,Z739⟩,⟨Z1968,Z7360,Z1968,Z1968⟩,Z2979,Z4927⟩,⟨⟨(R u118 Z1139 118),Z6853,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2159,(R Z7521 u89 89),Z2159,Z2159⟩,(R u118 Z3202 118),Z5173⟩⟩,⟨⟨⟨Z267,(R Z6058 u89 89),Z267,Z267⟩,⟨(R u32 Z1520 32),(R Z7097 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2344,(R Z7732 u89 89),Z2344,Z2344⟩,Z3701⟩,⟨⟨(R Z564 u67 67),(R Z6415 u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7255 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4496⟩,⟨⟨Z777,Z6771,Z777,Z777⟩,⟨Z2015,Z7409,Z2015,Z2015⟩,Z3026,Z5015⟩,⟨⟨(R u96 Z1232 96),(R Z6890 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2192,Z7543,Z2192,Z2192⟩,(R u48 (R u32 Z3274 32) 48),Z5264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5597,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1355 u89 89),(R Z6982 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2238,(R Z7588 u83 83),Z2238,Z2238⟩,Z3434⟩,⟨⟨(R Z347 u67 67),(R Z6206 u74 74),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1576 32),Z7138,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),Z7779,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3829⟩,⟨⟨Z650,Z6590,Z650,Z650⟩,⟨Z1871,Z7310,Z1871,Z1871⟩,(R (R Z2835 u115 115) u117 117),Z4772⟩,⟨⟨Z1027,Z6802,Z1027,Z1027⟩,⟨(R u112 Z2067 112),Z7449,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108,Z5097⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5744,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7044 u74 74),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7610 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3531⟩,⟨⟨Z405,Z6294,Z405,Z405⟩,⟨(R u96 Z1644 96),(R (R Z7204 u74 74) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2437 112),Z3871⟩,⟨⟨Z679,Z6728,Z679,Z679⟩,⟨Z1951,(R Z7331 u83 83),Z1951,Z1951⟩,(R Z2942 u89 89),Z4861⟩,⟨⟨(R u85 Z1122 85),(R Z6832 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2130,(R Z7494 u83 83),Z2130,Z2130⟩,(R Z3153 u117 117),Z5136⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5996,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1466,Z7079,Z1466,Z1466⟩,⟨Z2332,(R Z7695 u89 89),Z2332,Z2332⟩,Z3620⟩,⟨⟨(R u3 Z529 3),Z6366,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1712,(R (R Z7225 u74 74) u83 83),Z1712,Z1712⟩,(R u112 Z2485 112),Z4160⟩,⟨⟨Z748,(R (R Z6751 u74 74) u83 83),Z748,Z748⟩,⟨Z1977,Z7367,Z1977,Z1977⟩,Z2991,Z4942⟩,⟨⟨(R u85 Z1177 85),Z6859,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2167,Z7527,Z2167,Z2167⟩,Z3223,Z5186⟩⟩,⟨⟨⟨Z289,Z6098,Z289,Z289⟩,⟨(R u32 Z1531 32),(R Z7103 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z7738,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3708⟩,⟨⟨Z591,(R Z6438 u83 83),Z591,Z591⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7261 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u118 Z2774 118),Z4656⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6779,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2020,(R Z7414 u83 83),Z2020,Z2020⟩,(R Z3046 u115 115),Z5058⟩,⟨⟨(R u96 Z1241 96),(R Z6903 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2209,Z7549,Z2209,Z2209⟩,(R u112 (R u96 Z3300 96) 112),Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1359 u74 74),(R Z6990 u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2255 48),(R Z7594 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3446⟩,⟨⟨Z354,Z6234,Z354,Z354⟩,⟨(R u96 Z1599 96),Z7155,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z7800,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3852⟩,⟨⟨Z656,Z6642,Z656,Z656⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7316,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2840,Z4812⟩,⟨⟨(R u116 Z1031 116),(R (R Z6807 u83 83) u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2074 112),Z7453,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3127 u53 53) u57 57),Z5116⟩⟩,⟨⟨⟨Z158,Z5830,Z158,Z158⟩,⟨(R u32 Z1432 32),Z7054,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,(R Z7616 u83 83),Z2306,Z2306⟩,Z3559⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6314,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1649 96),(R Z7208 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2472 112),Z3875⟩,⟨⟨Z697,Z6732,Z697,Z697⟩,⟨(R u118 Z1956 118),(R Z7346 u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2959,Z4904⟩,⟨⟨(R u85 Z1127 85),Z6841,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2135,(R Z7500 u83 83),Z2135,Z2135⟩,Z3158,Z5144⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6022,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1500 85),Z7086,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2336,(R Z7701 u89 89),Z2336,Z2336⟩,Z3663⟩,⟨⟨Z548,Z6392,Z548,Z548⟩,⟨Z1749,(R (R Z7241 u74 74) u89 89),Z1749,Z1749⟩,(R u50 (R u49 Z2530 49) 50),Z4224⟩,⟨⟨Z764,(R Z6756 u74 74),Z764,Z764⟩,⟨Z1991,(R Z7398 u83 83),Z1991,Z1991⟩,(R Z2997 u114 114),Z4986⟩,⟨⟨(R u85 Z1190 85),Z6865,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2179,Z7531,Z2179,Z2179⟩,Z3250,Z5217⟩⟩,⟨⟨⟨Z295,(R Z6126 u89 89),Z295,Z295⟩,⟨(R u32 Z1535 32),(R Z7118 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z7744,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3758⟩,⟨⟨Z611,(R Z6506 u89 89),Z611,Z611⟩,⟨Z1845,(R Z7270 u74 74),Z1845,Z1845⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4708⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6784,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2024,(R Z7420 u83 83),Z2024,Z2024⟩,Z3052,Z5064⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6949,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2224,Z7563,Z2224,Z2224⟩,Z3333,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5675,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1376,Z7002,Z1376,Z1376⟩,⟨(R u112 Z2273 112),(R Z7598 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3460⟩,⟨⟨Z378,Z6254,Z378,Z378⟩,⟨(R u96 Z1603 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2429 112),Z3860⟩,⟨⟨Z667,Z6706,Z667,Z667⟩,⟨(R Z1920 u117 117),(R (R Z7321 u83 83) u89 89),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u116 Z2872 116),Z4837⟩,⟨⟨(R u85 Z1076 85),(R Z6811 u83 83),(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7460,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3132,Z5125⟩⟩,⟨⟨⟨Z187,Z5958,Z187,Z187⟩,⟨(R u96 Z1446 96),Z7059,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z7629 u83 83),Z2314,Z2314⟩,Z3566⟩,⟨⟨Z478,Z6334,Z478,Z478⟩,⟨(R u96 Z1653 96),(R Z7214 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2477 112),Z3880⟩,⟨⟨(R Z723 u74 74),Z6738,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u118 Z1960 118),Z7354,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2965,Z4911⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z6847,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2144,(R Z7515 u89 89),Z2144,Z2144⟩,(R Z3184 u54 54),Z5156⟩⟩,⟨⟨⟨Z247,Z6042,Z247,Z247⟩,⟨(R u85 Z1507 85),Z7092,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2340,(R Z7709 u89 89),Z2340,Z2340⟩,Z3670⟩,⟨⟨(R Z559 u67 67),(R (R Z6406 u83 83) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1762 u114 114),(R Z7248 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u116 Z2672 116),Z4460⟩,⟨⟨Z772,(R Z6766 u83 83),Z772,Z772⟩,⟨Z2009,Z7403,Z2009,Z2009⟩,Z3018,Z4996⟩,⟨⟨(R u32 Z1216 32),Z6882,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2186 u74 74),Z7537,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3259,Z5249⟩⟩,⟨⟨⟨Z299,(R Z6174 u74 74),Z299,Z299⟩,⟨(R u96 Z1549 96),Z7128,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z7750,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3762⟩,⟨⟨Z618,Z6538,Z618,Z618⟩,⟨(R u116 Z1850 116),(R Z7291 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u118 (R Z2786 u114 114) 118),Z4755⟩,⟨⟨Z923,Z6791,Z923,Z923⟩,⟨(R u48 Z2032 48),(R Z7435 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3081,Z5070⟩,⟨⟨Z1316,Z6958,Z1316,Z1316⟩,⟨Z2230,(R (R Z7578 u83 83) u89 89),Z2230,Z2230⟩,Z3372,Z5436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24511 ok24511)
