import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35859 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3457357) (lf 137449960325156) (lf 106505)) (node (lf 61026049810471) (lf 8855274917277769089064) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504204) (lf 1157516373229092878) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930667) (lf 90169349013516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113811198713999) (lf 3195259) (lf 9002920928561263624234) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 9150485876150976970798) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610195) (lf 1157555956453589018) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641074869) (lf 115458251046926) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008792731) (lf 7379472332187444281368) (lf 9224434997425697816650) (lf 102815008792731)) (node (lf 67623924949019) (lf 9371846811632964010042) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 1157560356110778418) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 16509747220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 9371783744745506291740) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 1044909887320129544) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 6272631660065350516762) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630375) (lf 3539291) (lf 9224416962136467374116) (lf 1630375)) (node (lf 131403384971407) (lf 9298086847040151207976) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 90170758299668) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 135249326424076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059469) (lf 7379454313390888255504) (lf 137450899849266) (lf 114908697059469)) (node (lf 65424633258007) (lf 9150666020136072118318) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 1157536165915082788) (lf 48934106587207) (lf 48934106587207)) (node (lf 139654621749462) (lf 747680004065902612) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 85837127663781805736230924) (lf 6715425574329711493144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 9371927876426256826426) (lf 138001260109995) (lf 138001260109995)) (node (lf 122610245066907) (lf 1157552660871446598) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099197104318) (lf 6272586621870053474326) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 97318121808009) (lf 6862963501421172195358) (lf 97318121808009) (lf 97318121808009)) (node (lf 2105529) (lf 9372062999808240975958) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 8560027915313891016712) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 8707628899397204787226) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13490135177) (lf 3178857) (lf 129753513033766) (lf 13490135177)) (node (lf 7583703057) (lf 7896026213243641315372) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 141303216979988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 6125012664882062114830) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 6198817661073102192664) (lf 129755928952906) (lf 30238650343447)) (node (lf 135802505322647) (lf 7896044233139708969014) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 1157533967026012198) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 891802890870751252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87421577519247) (lf 7896044216647034552344) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107765) (lf 9150548940839411433544) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1157560358258262098) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 9002749780780306956310) (lf 3350935) (lf 3350935))) (node (node (lf 102816082665643) (lf 8043618172535514284062) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 1157515273314795528) (lf 1646665) (lf 1646665)) (node (lf 1908901) (lf 9076563770976462258184) (lf 1908901) (lf 1908901)) (node (lf 3277107) (lf 91270471270436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112161729937549) (lf 3506545) (lf 9224434977634488516646) (lf 112161729937549)) (node (lf 102816619602099) (lf 9150548925446248644652) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 1157555956185153558) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 9076536752677232869390) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107194376) (lf 6346436649659320827928) (lf 130857722298476) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9150548930943806783542) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 1157540564364312618) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 1125991174495322132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3020234789) (lf 9371873814539030609944) (lf 3020234789) (lf 3020234789)) (node (lf 4228341791) (lf 9371927886321861476428) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 1157562559697469558) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 111060741341206) (lf 3162391) (lf 3162391))) (node (node (lf 103915460059301) (lf 9372026940224896368670) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979639883) (lf 1157507577001721868) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638012073) (lf 8781559980984648679432) (lf 15638012073) (lf 15638012073)) (node (lf 3227975) (lf 97867541135396) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 303117) (lf 3195219) (lf 8781541981979301953572) (lf 303117)) (node (lf 61026049777679) (lf 7896107275837910876200) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849485) (lf 17248141326) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 8707610877302113878028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3309947) (lf 9224317886243199926314) (lf 113811198828687)) (node (lf 134702322573477) (lf 9371864819434403758126) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544200349672429731860) (lf 1157516374705487908) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16443416757) (lf 134149948997646) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265185861787) (lf 6715398552731947221016) (lf 9224444023316650246252) (lf 102265185861787)) (node (lf 94905178124558541550665754) (lf 8043708259921224646714) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 17248632906) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243728959) (lf 1107994367903711252) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1384489) (lf 9372026939125384740892) (lf 1384489) (lf 1384489)) (node (lf 96718788214909369626001440) (lf 9372062995410194464846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 1125974681820758024) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 7453223280784909303834) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 9076870031144286797860) (lf 2751602697)) (node (lf 8781505959783715651750) (lf 8855419032465845207080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61029271330831) (lf 141298653020180) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856929871) (lf 738668406630416398) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7674638256168252850316) (lf 9371765723749927010320) (lf 8707809056576439468082) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9372080992216517935150) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470487) (lf 1157559255659610148) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371592886) (lf 1044917583901540372) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 990895282853224602) (lf 6863008534118911098904) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029098) (lf 9298276008120105762874) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1157560357452955718) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 8781343815899115896854) (lf 1056893) (lf 1056893))) (node (node (lf 8560118009301034123428) (lf 6715398556030482104350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 9076536749378697986056) (lf 1810641) (lf 1810641)) (node (lf 3260715) (lf 111061009776666) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900812294652559497) (lf 3244397) (lf 137450094542886) (lf 900812294652559497)) (node (lf 16174686383) (lf 8855274919476792344620) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 1157509776696098838) (lf 7583965263) (lf 7583965263)) (node (lf 131957436039342) (lf 7305604285601620901902) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1252030385236410391) (lf 6715326495137909162008) (lf 137452510462026) (lf 1252030385236410391)) (node (lf 9076653869361651925142) (lf 8855337975369133785142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 1157554857747251238) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979483) (lf 1062939679260966932) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104918) (lf 7896107267041817853976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107381) (lf 9150566955237920948296) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1157559260223012968) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 7453232285785140805654) (lf 3482023) (lf 3482023))) (node (node (lf 12483674283) (lf 7600959365160463040542) (lf 12483674283) (lf 12483674283)) (node (lf 99135754527527676485877768) (lf 17248092168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134156258181284) (lf 8781451894593591590920) (lf 134156258181284) (lf 134156258181284)) (node (lf 3424565) (lf 8707610890496253411364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171471) (lf 3211639) (lf 111062083518506) (lf 1171471)) (node (lf 12483723443) (lf 9372026947921477763116) (lf 12483723443) (lf 12483723443)) (node (lf 1728595) (lf 1157515274522755098) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9076545759876487626766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 972865490711134344) (lf 6862945483724127797272) (lf 134156391448686) (lf 972865490711134344)) (node (lf 12416622761) (lf 9298140897932261146678) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 1157559256062263338) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 1062942977795899412) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 11611218085) (lf 9298122867041077215256) (lf 11611218085) (lf 11611218085)) (node (lf 8523341879) (lf 9298276018015710412876) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 639585915219591176) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 130851950936086) (lf 3293463) (lf 3293463))) (node (node (lf 130304812884139) (lf 7379481348182792060968) (lf 130304812884139) (lf 130304812884139)) (node (lf 1486246157188956235) (lf 1157518572118163468) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117024664621220008) (lf 9224443968341068857352) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375433) (lf 8707664933691781955620) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1237129) (lf 3342675) (lf 8707773020082839044132) (lf 1237129)) (node (lf 131403519221931) (lf 9298059825442386935848) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472298815628) (lf 1157552657113350158) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13429788193594314407980) (lf 97865930522636) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 44531361898505) (lf 3416479) (lf 108863597101106) (lf 44531361898505)) (node (lf 1098981675520925860) (lf 9150512897748741242926) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 1157522971775352868) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 8781541969884674048014) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119859250970779) (lf 7600842268271616311320) (lf 119859250970779) (lf 119859250970779)) (node (lf 103916399583387) (lf 9371873833230728282170) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 15839010924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889967) (lf 1126015363751493652) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112241161) (lf 6420223629252828135454) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564833) (lf 9372081013107238862932) (lf 1564833) (lf 1564833)) (node (lf 1056863) (lf 7305604282303086018568) (lf 1056863) (lf 1056863)) (node (lf 3178789) (lf 8781388854094412939290) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 7305676356389798494246) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 9298239969427482083368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439695047) (lf 2105364) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 1044913185855012878) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004497941) (lf 9371909838938003128336) (lf 127556637229126) (lf 29139004497941)) (node (lf 135802102669463) (lf 9371864822732938641460) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 1157562554194542628) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445950812216) (lf 10334978068) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 7822239225953552613400) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 9371864833728054919240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 1157554860163170378) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 6567779563046216957974) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034107016) (lf 7895990176750040891422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 179225630408775) (lf 9298276037806919712880) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 7748380183268449107976) (lf 2105561) (lf 2105561)) (node (lf 3391789) (lf 130852219371546) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42333143965709) (lf 3285391) (lf 9076689888258703278118) (lf 42333143965709)) (node (lf 16174686377) (lf 7822338316140471222316) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 10066599958) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946281) (lf 6272631653468280750094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 7600770210677578252312) (lf 134154512400466) (lf 12282224791)) (node (lf 1515577) (lf 7896134305132256542774) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1157562554328760358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 765703198936973332) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 9298059816646293913624) (lf 270365) (lf 270365)) (node (lf 12685058221) (lf 9372062992111659581512) (lf 12685058221) (lf 12685058221)) (node (lf 105181121517887267174711324) (lf 1157559260491448428) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3211535) (lf 93468555034646) (lf 3211535) (lf 3211535))) (node (node (lf 59927477723179) (lf 7896161313535881281566) (lf 59927477723179) (lf 59927477723179)) (node (lf 1044953874766045382) (lf 1157555955245629448) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 115457848393736) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 6567806592340562624548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 43433863667727) (lf 3342711) (lf 130853293113386) (lf 43433863667727)) (node (lf 64325524299827) (lf 7896026214343152943150) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505596499) (lf 10805788698) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768820) (lf 97866064740366) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1269787) (lf 7822176175558769311768) (lf 137455329034356) (lf 1269787)) (node (lf 16711622825) (lf 9298276005921082507318) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 1157533967831318578) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 1107983372787269652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368103) (lf 9372080980121890029592) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 8043744299713359953998) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 693629111150739464) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 8707773012386257649686) (lf 3473689) (lf 3473689))) (node (node (lf 103915460010125) (lf 6715425583125804515368) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593524939) (lf 1157554856002420748) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742763) (lf 738667307118788620) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 108862657576996) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1368207) (lf 3424599) (lf 9076743930354720194596) (lf 1368207)) (node (lf 96218744414351) (lf 9371864816135868874792) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 1157560353694859278) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314162220) (lf 127552744914956) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 129754318340146) (lf 82209907429036952849072136)) (node (lf 65424767508503) (lf 9150548926545760272430) (lf 65424767508503) (lf 65424767508503)) (node (lf 134154915848402) (lf 17248321572) (lf 134154915848402) (lf 134154915848402)) (node (lf 1684415537923153974) (lf 9224434964440348983310) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85835946946058649289785356) (lf 8855220865286147522584) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001528610995) (lf 9371909862027747311674) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139083) (lf 17248993398) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204310388927) (lf 1108016358136594452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101716168335525) (lf 7379454321087469649950) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548449) (lf 9150666042126304673878) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 90169080578056) (lf 1056857) (lf 1056857)) (node (lf 3227943) (lf 6567788572444494970906) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268844169) (lf 3228003) (lf 108862791794726) (lf 10268844169)) (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 115459526115348) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541573166) (lf 6567716508253387145230) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5704491029) (lf 6198808653873847435288) (lf 135253218738246) (lf 5704491029)) (node (lf 100617327796375) (lf 9150666023434607001652) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 11140382753) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 1107970178647539732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664234464075638292494) (lf 9297978751853001097240) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094124061) (lf 9298086864632337252424) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1157552661676752978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 7748371183765775745046) (lf 3219847) (lf 3219847))) (node (node (lf 10994736881380318609451) (lf 7600869293167915466782) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13893181639) (lf 141303082745889) (lf 13893181639) (lf 13893181639)) (node (lf 9445732885817342951584) (lf 9224119709167897591816) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359023) (lf 9003056027753991962650) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 8707809049979369701414) (lf 112711552868493)) (node (lf 1378133375436881971) (lf 9298086849239174463532) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 1157536164975558678) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 7748371179367729233934) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870386419859607) (lf 8855148807692109463576) (lf 130857453863016) (lf 963870386419859607)) (node (lf 3825639449) (lf 7896161326730020814902) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 17248370730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 67627146502203) (lf 909818389160312852) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319069) (lf 7896134288639582126104) (lf 1319069) (lf 1319069)) (node (lf 16980091053) (lf 9150512914241415659596) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 1157560360137310318) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 97866601611286) (lf 3440913) (lf 3440913))) (node (node (lf 90673421238059478307602444) (lf 8855419026968287068190) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769480) (lf 1157503178955145228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 134149546344456) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522881) (lf 7748398213060121411620) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1216014783430770703) (lf 3449251) (lf 8781541985277836836906) (lf 1216014783430770703)) (node (lf 93089501971846011145191444) (lf 8855274920576303972398) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14363033811) (lf 945844442769276954) (lf 14363033811) (lf 14363033811)) (node (lf 139104933028053) (lf 9076599803072016171022) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738740763) (lf 9150341748868272947224) (lf 9224434995226674561094) (lf 50031738740763)) (node (lf 67624193450035) (lf 8043681238323460374586) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 1062947377252237362) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 15570108436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 161631296618535) (lf 6862963500321660567580) (lf 161631296618535) (lf 161631296618535)) (node (lf 12819292319) (lf 9371909873022863589454) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 9126969352) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 8707908120375079010326) (lf 3277083) (lf 3277083))) (node (node (lf 8707709976289488486540) (lf 9150404808059149271080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 141296773791758) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 1071933684510261260) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 129753378816036) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 172041) (lf 3490125) (lf 7453376408669798318116) (lf 172041)) (node (lf 61027123585067) (lf 9150422822457658785832) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323595) (lf 1157518572252381198) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 7748371178268217606156) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745353871) (lf 3219847) (lf 9224281857446180896810) (lf 11745353871)) (node (lf 101716973740197) (lf 9371846805035894243374) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327672045651) (lf 1157559254988521498) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549845) (lf 127552879132686) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194837147) (lf 7600833261072361553944) (lf 8781713144053909782610) (lf 120407194837147)) (node (lf 67623924883483) (lf 8855355991966666555450) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398212635) (lf 1157562555134066738) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872510601273245884) (lf 16778215444) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282306727) (lf 9371864809538799108124) (lf 12282306727) (lf 12282306727)) (node (lf 9371806279240076607646) (lf 9150666037728258162766) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038159) (lf 1062924286098046984) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 6567779565245240213530) (lf 3440925) (lf 3440925)))) (node (node (node (lf 891803995751956616) (lf 3178845) (lf 8781713118765142343716) (lf 891803995751956616)) (node (lf 131404458746023) (lf 9371873823335123632168) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330887) (lf 90168610816020) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135039063399170220) (lf 137448349712396) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 97316510998665) (lf 6862963493724590800912) (lf 7748524321546269409330) (lf 97316510998665)) (node (lf 34638307581975) (lf 9298239972726016966702) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 1157552658589745188) (lf 48934106587159) (lf 48934106587159)) (node (lf 139654621749430) (lf 10066509844) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 103914386186381) (lf 7379508360984463310872) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109979) (lf 9150666026733141884986) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356811) (lf 1157554859894734918) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 6567734527049943171094) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168319113) (lf 8855211861385427648542) (lf 101716168319113) (lf 101716168319113)) (node (lf 1450145) (lf 9372081014206750490710) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 8707601867903835865096) (lf 2105567) (lf 2105567)) (node (lf 3162411) (lf 9224137733462011756570) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13490266249) (lf 3211625) (lf 130853024677926) (lf 13490266249)) (node (lf 11879702701) (lf 9371765739143089799212) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 141303619682324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 6272586617472006963214) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47830836387863) (lf 6346391613663047041048) (lf 130855440597066) (lf 47830836387863)) (node (lf 135801968320663) (lf 8855274924974350483510) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1157536166049300518) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 909817289648668692) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 122608365592731) (lf 7527172385566955733016) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094009373) (lf 9298122893429356281928) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1157562557281550418) (lf 6241869853) (lf 6241869853)) (node (lf 3391749) (lf 9224110709665224228886) (lf 3391749) (lf 3391749))) (node (node (lf 102266259734699) (lf 8855274911780210950174) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729796874311) (lf 1157516372826439688) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007277) (lf 9224137723566407106568) (lf 2007277) (lf 2007277)) (node (lf 3309875) (lf 7305658340891777351716) (lf 3309875) (lf 3309875)))) (node (node (node (lf 918828892453732493) (lf 3178869) (lf 97867943788586) (lf 918828892453732493)) (node (lf 102266796671155) (lf 9298122878036193493036) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948553) (lf 1157559254720086038) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 9224110705267177717774) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101715094462601) (lf 6420223625954293252120) (lf 134156257230956) (lf 101715094462601)) (node (lf 12416639145) (lf 9298122883533751631926) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 1157552658992398378) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 11408850964) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3557105701) (lf 7896161310237346398232) (lf 3557105701) (lf 3557105701)) (node (lf 8523341883) (lf 9150666036628746534988) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 76974940848136) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 115458787917846) (lf 3211543) (lf 3211543))) (node (node (lf 95119232770189) (lf 9372062969021915398174) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328519692063703115) (lf 1157509776025010188) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136905372803273) (lf 9224281838754483224584) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 7305712384087305895972) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 303125) (lf 3227987) (lf 9076689887159191650340) (lf 303125)) (node (lf 91277957943850287122169870) (lf 8043681228427855724584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 1157533965415399438) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 9224119711366920847372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837191354318991) (lf 3342715) (lf 8781713122063677227050) (lf 927837191354318991)) (node (lf 846777897163571364) (lf 7896134300734210031662) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 102762974726248130400632852) (lf 765702107411333156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982617780) (lf 135249460641806) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119857371906203) (lf 6862972505321892069400) (lf 9224471044914414518380) (lf 119857371906203)) (node (lf 103916399648939) (lf 8855364999165921312826) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072629275) (lf 14094180434) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 1044946171204288532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 22542605918217) (lf 9372062967922403770396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564861) (lf 9372081009808703979598) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 82472499068936) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 7748371185964799000602) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 9224443983734231646244) (lf 4899086345)) (node (lf 8781442908838841073806) (lf 9150566937645734903848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 270356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929839) (lf 765690004797292558) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7674638256168252850312) (lf 7822320286348798918672) (lf 8781596032871411892274) (lf 7674638256168252850312)) (node (lf 101717107957911) (lf 9371765743541136310324) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 1107975676944629796) (lf 65426781003847) (lf 65426781003847)) (node (lf 139654554370230) (lf 1071939182068416532) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 9372062984415078187066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 1157562556476244038) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9076491721079005593622) (lf 1056889) (lf 1056889))) (node (node (lf 8560081976655523119240) (lf 6862972508620426952734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 9298276025712291807322) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 9224110701968642834440) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 115459056353306) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155085) (lf 3211631) (lf 7748524314949199642662) (lf 1155085)) (node (lf 11879686313) (lf 9297996777246626889772) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157516373765963798) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788145326) (lf 8781343811501069385742) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1252047977422454807) (lf 6862900447727854010392) (lf 127557442535506) (lf 1252047977422454807)) (node (lf 9076626847213796245654) (lf 9150485880549023481910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 1157555957258895398) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 1071946878649925652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843104910) (lf 8043681219631762702360) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107373) (lf 9298239987019668127816) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1157560359734657128) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 7748380190965030502422) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 12101532535098593320968) (lf 1157533965012746248) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 9224173752363426136072) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 9002758795676143108132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 115460130095146) (lf 25840603766799)) (node (lf 12483739827) (lf 9372080991117006307372) (lf 12483739827) (lf 12483739827)) (node (lf 50033618231379) (lf 1157516374034399258) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 93468018163726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454294) (lf 7379454317788934766616) (lf 135255903092846) (lf 972878685320454294)) (node (lf 12416622745) (lf 9150666024534118629430) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 1157560355573907498) (lf 8120901657) (lf 8120901657)) (node (lf 138555311210682) (lf 1071950177184858132) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 12148088997) (lf 9371909843336049639448) (lf 12148088997) (lf 12148088997)) (node (lf 4228243487) (lf 9372062994310682837068) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 6051171642093026263048) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 134150485868566) (lf 3326231) (lf 3326231))) (node (node (lf 130303739125901) (lf 7600842277067709333544) (lf 130303739125901) (lf 130303739125901)) (node (lf 1486246157188972619) (lf 10805673996) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7449976939) (lf 9224479997138087886856) (lf 7449976939) (lf 7449976939)) (node (lf 3457353) (lf 9002812838871671652388) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1368201) (lf 3391829) (lf 8781559996377811468324) (lf 1368201)) (node (lf 97318524477583) (lf 9371846801737359360040) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1157554856136638478) (lf 1695823) (lf 1695823)) (node (lf 13429734148749316948012) (lf 108861046964236) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 44531361882121) (lf 3441021) (lf 111062620389426) (lf 44531361882121)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 11006148641) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440148023) (lf 8560199055398266290190) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 7822203197156533583896) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 7896161328929044070458) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 17248911468) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889951) (lf 1126027458379579412) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 57727112224777) (lf 6641584558137745408030) (lf 57727112224777) (lf 57727112224777)) (node (lf 2105535) (lf 8855419057754612645974) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 6125057697579801018376) (lf 761945) (lf 761945)) (node (lf 3195173) (lf 9002749782979330211866) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 97867675353126) (lf 40133852274697)) (node (lf 3288719377) (lf 9372026945722454507560) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717255) (lf 141300532297748) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438324303) (lf 1125977980355641358) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 9372026932528314974224) (lf 129755660517446) (lf 46731190542357)) (node (lf 105015642841255) (lf 8855364995867386429492) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907479) (lf 765703206922960934) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 891797393312530452) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 7896026202248525037592) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 8043708267617806041160) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1157555959674814538) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 90170020102166) (lf 2105593) (lf 2105593))) (node (node (lf 1400875) (lf 8855220868584682405918) (lf 1400875) (lf 1400875)) (node (lf 179226167279687) (lf 9372063014101892137072) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 8707610875103090622472) (lf 1777825) (lf 1777825)) (node (lf 3440941) (lf 134150754304026) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 9224263840848648126502) (lf 42334217805837)) (node (lf 16174686353) (lf 8855355984270085161004) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 10805755926) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 90169483231246) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429708439) (lf 7822131139562495524888) (lf 135254024044626) (lf 14429708439)) (node (lf 3825655861) (lf 8855364996966898057270) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 801734202965245994) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243630683) (lf 801731996492808212) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 270361) (lf 9371846792941266337816) (lf 270361) (lf 270361)) (node (lf 12685058205) (lf 9372081006510169096264) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1157560360003092588) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 7453250300183650320406) (lf 3244303) (lf 3244303))) (node (node (lf 59926403964941) (lf 8043744273325080887326) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211819656) (lf 1157559253780561928) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500509225) (lf 127552476479496) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 93469494558756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1215997190170869775) (lf 3375481) (lf 134151828045866) (lf 1215997190170869775)) (node (lf 29140480991253) (lf 9150404811357684154414) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 17248239642) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 8560090969007209201678) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 32437673631771) (lf 7895963151853741735960) (lf 137455463252086) (lf 32437673631771)) (node (lf 16711622809) (lf 9372062982216054931510) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 1157536166854606898) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366109) (lf 13288128532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30239724216359) (lf 6420178592157042720796) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325087) (lf 8855401038958056620110) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 738665108095533064) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 8707809041183276679190) (lf 3490073) (lf 3490073))) (node (node (lf 130304812884133) (lf 7379508369780556333096) (lf 130304812884133) (lf 130304812884133)) (node (lf 13826097355) (lf 1157555955514064908) (lf 13826097355) (lf 13826097355)) (node (lf 8255299691) (lf 801717702841499660) (lf 8255299691) (lf 8255299691)) (node (lf 3195211) (lf 111061680865316) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1630351) (lf 3359067) (lf 9224317882944665042980) (lf 1630351)) (node (lf 131403384971431) (lf 7896134297435675148328) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 1157562552718147598) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980517101) (lf 129751768203276) (lf 16980517101) (lf 16980517101))) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 130853829984306) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 9371909855430677545006) (lf 34638307680295) (lf 34638307680295)) (node (lf 134155184283858) (lf 1157533966891794468) (lf 134155184283858) (lf 134155184283858)) (node (lf 1684412239320891446) (lf 9003083042754686468110) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127537679366701088780) (lf 9150368770466037219352) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 105015911211163) (lf 8855419042361449857082) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 17249026170) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099734106334) (lf 1126030756914511892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 92919941079177) (lf 7600815249972386922526) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105533) (lf 9298239994716249522262) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 7305649318299359805448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 91269800181786) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11342585993) (lf 3260771) (lf 111061815083046) (lf 11342585993)) (node (lf 7583703085) (lf 7600842279266732589100) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 141301337702420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666798638) (lf 82472901722126) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801187861) (lf 6420169582758764707864) (lf 137452242026566) (lf 46732801187861)) (node (lf 135801968418983) (lf 9298239976024551850036) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 11141390374) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 765702099425329172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550798358) (lf 9371765728147973521432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107771) (lf 9371873840927309676616) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1157554860700041298) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 8560027923010472411158) (lf 3252619) (lf 3252619))) (node (node (lf 1342130966160048171) (lf 7896026205547059920926) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14430052551) (lf 1157502079175065608) (lf 14430052551) (lf 14430052551)) (node (lf 2900074) (lf 93467615510536) (lf 2900074) (lf 2900074)) (node (lf 3162419) (lf 9224434971037418749978) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 9076743931454231822374) (lf 112711552966797)) (node (lf 168228903354419) (lf 9371873825534146887724) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 1157540563022135318) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 8560027918612425900046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13745439023113) (lf 9150296712871999160344) (lf 134155988795496) (lf 13745439023113)) (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1157533967294447658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13946306041455445885018) (lf 1062940778772611092) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1319065) (lf 8043708241229526974488) (lf 1319065) (lf 1319065)) (node (lf 16980091037) (lf 9298086866831360507980) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1157562559160598638) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 7453286328980669349910) (lf 3457297) (lf 3457297))) (node (node (lf 97318390292645) (lf 9371927861033094037534) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874766045320) (lf 88520081440780) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361843598065704) (lf 135249057988616) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3547567) (lf 8560054952304818077732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10671497359) (lf 3473785) (lf 8560199070791429079082) (lf 10671497359)) (node (lf 93091568025198314593337380) (lf 9371783754641110941742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14631469267) (lf 1157540563290570778) (lf 14631469267) (lf 14631469267)) (node (lf 139104933028021) (lf 9224173755661961019406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270046982769180699) (lf 9297915701458217795608) (lf 9224317903835385970762) (lf 1270046982769180699)) (node (lf 67624193450027) (lf 8855337977568157040698) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885001) (lf 1157554858552557618) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131228) (lf 15838576660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 161631833489447) (lf 9150404801462079504412) (lf 161631833489447) (lf 161631833489447)) (node (lf 17114325175) (lf 8855419053356566134862) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 891787497707831304) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 9224434968838395494422) (lf 3293467) (lf 3293467))) (node (node (lf 8707709976289488437388) (lf 9371765736944066543656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59929625469003) (lf 1157507577135939598) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266859) (lf 1107962482066096140) (lf 8255266859) (lf 8255266859)) (node (lf 3342667) (lf 130852890460196) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 303113) (lf 3359055) (lf 7748524313849688014884) (lf 303113)) (node (lf 61026049810447) (lf 7600959370658021179432) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082829) (lf 1157522970298957838) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 9076536751577721241612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892837519) (lf 3244411) (lf 8707809052178392956970) (lf 13892837519)) (node (lf 134702591025331) (lf 7600977388355065577518) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158293) (lf 1157560354500165658) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549813) (lf 129751902421006) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073885339) (lf 7895981166252251250712) (lf 9224435001823744327762) (lf 120409073885339)) (node (lf 94902964506261946789871642) (lf 9371864826031473524794) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626072694859) (lf 13288874054) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 945864778902454292) (lf 2089087) (lf 2089087))) (node (node (lf 12282355879) (lf 7896161312436369653788) (lf 12282355879) (lf 12282355879)) (node (lf 499769) (lf 9298239990318203011150) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 1071931485487005704) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 90170288537626) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3318163) (lf 9076861023945032040484) (lf 1122313)) (node (lf 131403384938639) (lf 8855401018067335692328) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 141298250317844) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 9224281840953506480140) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 8855220860888101011472) (lf 8707773027779420438578) (lf 114908697043081)) (node (lf 65425170161687) (lf 9372026949020989390894) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 1157554857613033508) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371592886) (lf 891795194289242132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121506572230797) (lf 7600869289869380583448) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260044443) (lf 9298239979323086733370) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245001371) (lf 1157555959406379078) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 84672461881366) (lf 2105473) (lf 2105473))) (node (node (lf 128104447385737) (lf 9297933719155262193694) (lf 128104447385737) (lf 128104447385737)) (node (lf 2105521) (lf 9150666044325327929434) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 8781388844198808289288) (lf 1826977) (lf 1826977)) (node (lf 3195179) (lf 97866870046746) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261177481) (lf 3309929) (lf 134151559610406) (lf 110512261177481)) (node (lf 11879702697) (lf 7527109346167288709164) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 141303753916436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654084813006) (lf 6567734522651896659982) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 47832447000599) (lf 6420178589958019465240) (lf 134153975529546) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 9150422830154240180278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 1157540564095877158) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 945846087204503572) (lf 2056315) (lf 2056315))) (node (node (lf 7010483411371519295630) (lf 7600959361861928157208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389107757) (lf 9371909869724328706120) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1157554862176436328) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 91269531746326) (lf 3416479) (lf 3416479))) (node (node (lf 11678351531) (lf 9297996769550045495326) (lf 11678351531) (lf 11678351531)) (node (lf 57729259986953) (lf 9127075848) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941669) (lf 97865662087176) (lf 1941669) (lf 1941669)) (node (lf 3326259) (lf 7453232293481722200100) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112161730035853) (lf 3277173) (lf 7453286339975785627690) (lf 112161730035853)) (node (lf 102266796671155) (lf 9371909854331165917228) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 1157560354231730198) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 6567788565847425204238) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 6641584554839210524696) (lf 135255768875116) (lf 119309428007049)) (node (lf 12416639129) (lf 9371909859828724056118) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1157554858015686698) (lf 8120901717) (lf 8120901717)) (node (lf 139654890217690) (lf 891806189405683732) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1315079681447624741) (lf 8043744270026546003992) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4228309039) (lf 9298239989218691383372) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 8781280757807751200776) (lf 16980353181) (lf 16980353181)) (node (lf 3227927) (lf 127553416003606) (lf 3227927) (lf 3227927))) (node (node (lf 130303739125925) (lf 9372080983420424912926) (lf 130303739125925) (lf 130303739125925)) (node (lf 1486237360290627659) (lf 738678858970333196) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789159081) (lf 8781713103371979554824) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293511) (lf 7453286336677250744356) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1170955695667904520) (lf 3277139) (lf 9224263839749136498724) (lf 1170955695667904520)) (node (lf 97318524510375) (lf 8855337967672552390696) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472298815690) (lf 1157536164438687758) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792233005) (lf 93467883945996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 3375485) (lf 9224434979833511772202) (lf 1187857)) (node (lf 9002857885867424759972) (lf 8043708253324154880046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1157518573728776228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 137448483930126) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952629915) (lf 7379481339386699038744) (lf 9224480052113669275756) (lf 981886983952629915)) (node (lf 103916399648923) (lf 9150512904345811009594) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 17248698450) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186097745982) (lf 1062960569982205972) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112241189) (lf 9372080982320913285148) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564857) (lf 9298239993616737894484) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 6051225685288554807304) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 8560027925209495666714) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899151881) (lf 3473761) (lf 9224480012531250675748) (lf 4899151881)) (node (lf 8781505959783715651726) (lf 9371927866530652176424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1318932) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 9529622542) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 111063962566726) (lf 7674638256168252833928)) (node (lf 135802102669491) (lf 8855274923874838855732) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 1157560355171254308) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1107967979624251412) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 7527091320773662916632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9224227824150619963546) (lf 9372080998813587701818) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 1157540566511796298) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 9224065673668950442006) (lf 1056881) (lf 1056881))) (node (node (lf 8560118005452542083208) (lf 7379481342685233922078) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468220762757857351) (lf 9372063002007264231514) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 91268592222216) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 127553684439066) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1946296333) (lf 3244399) (lf 8707755006783841157158) (lf 1946296333)) (node (lf 11879686289) (lf 9371783753541599313964) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1157518572789252118) (lf 5436448841) (lf 5436448841)) (node (lf 139654017433774) (lf 9224065669270903930894) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1252047979033067543) (lf 7379409281792660979736) (lf 129756465823826) (lf 1252047979033067543)) (node (lf 9076653869361651826838) (lf 9371846809433940754486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1157559255793827878) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732002907) (lf 1107975676205760532) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8191210140627843072142) (lf 8855337958876459368472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107357) (lf 9372026963314640552008) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1157562558757945448) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 8781397859094644441110) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 8855364983772758523934) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 1157552656710696968) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 108860778528776) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 9076545771971115532324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43432789811215) (lf 3277175) (lf 127554758180906) (lf 43432789811215)) (node (lf 1482805) (lf 6863008546213539004462) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 1157518573057687578) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329169461) (lf 8707628892800135020558) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 7527028270378879615000) (lf 137454926381166) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 9298239977124063477814) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 1157562554597195818) (lf 14564384981) (lf 14564384981)) (node (lf 139654822838458) (lf 1107978974740693012) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 12148121765) (lf 9372026936926361485336) (lf 12148121765) (lf 12148121765)) (node (lf 8523341855) (lf 9372081008709192351820) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 78074452492296) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 135249997512726) (lf 3408153) (lf 3408153))) (node (node (lf 97318390243469) (lf 8855220874082240544808) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 17248124940) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 78074720927756) (lf 8255283307) (lf 8255283307)) (node (lf 3490121) (lf 9076599815166644076580) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1630345) (lf 3424597) (lf 9076707901557701165092) (lf 1630345)) (node (lf 131403519221927) (lf 8855355982071061905448) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139655) (lf 1157555955648282638) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630434348) (lf 111060070252556) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 82208726765350394861289480) (lf 3473789) (lf 115460666966066) (lf 82208726765350394861289480)) (node (lf 31339772796951) (lf 9371873826633658515502) (lf 31339772796951) (lf 31339772796951)) (node (lf 120960776315090) (lf 11007172644) (lf 120960776315090) (lf 120960776315090)) (node (lf 69826975031351) (lf 8781596013080202592270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944730714125) (lf 7895990173451506008088) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 8043744288718243676218) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139091) (lf 17248927854) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 1071986461069115412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 89464347826477860678582280) (lf 6715371534432717832222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1548473) (lf 9298140915524447191126) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 6272631650169745866760) (lf 1056861) (lf 1056861)) (node (lf 3162407) (lf 9076536759274302636058) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 8707664934791293583398) (lf 40134926016521)) (node (lf 7583703087) (lf 9298275998224501112872) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 111061479538708) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438324271) (lf 5682272792713718054926) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3556974613) (lf 9372080975723843518480) (lf 130855172161606) (lf 3556974613)) (node (lf 105015642841239) (lf 9150512901047276126260) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426780905495) (lf 1157518573862993958) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 1044919782924828692) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696838159) (lf 8043600154838469885976) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124085) (lf 8855365006862502707272) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 1157560357721391178) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 7305649325995941199894) (lf 2105585) (lf 2105585))) (node (node (lf 32438747504683) (lf 9297942726354516951070) (lf 32438747504683) (lf 32438747504683)) (node (lf 179226167328839) (lf 9372081028500401651824) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 8781397851398063046664) (lf 2105553) (lf 2105553)) (node (lf 3457325) (lf 135250265948186) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 8707773021182350671910) (lf 95118293082253)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 17248206870) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 7305649321597894688782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 7895918115857467949080) (lf 137453047332946) (lf 118209782210711)) (node (lf 3825655849) (lf 9150512902146787754038) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 1157522972178006058) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243630651) (lf 11140382740) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 270353) (lf 9371864807339775852568) (lf 270353) (lf 270353)) (node (lf 16980091061) (lf 7822347340931912024140) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1157562559026380908) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 8707628897198181531670) (lf 3293455) (lf 3293455))) (node (node (lf 59926403915789) (lf 9298122870339612098590) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 1157560353292206088) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621361844068098120) (lf 129751499767816) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473729) (lf 7305676355290286866468) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1216014782356914191) (lf 3408249) (lf 135251339690026) (lf 1216014782356914191)) (node (lf 64324987412517) (lf 7600896323561772761134) (lf 64324987412517) (lf 64324987412517)) (node (lf 119861130461395) (lf 1157533966220705818) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675407238955171892) (lf 8781451897892126474254) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50029859676187) (lf 8043537104443686584344) (lf 8560199086184591867974) (lf 50029859676187)) (node (lf 1531963) (lf 9372080996614564446262) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1157540564901183538) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 13556596756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324087980348211239) (lf 9371657643955939688476) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325179) (lf 9150548944137946316878) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 747672307484491784) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 9076743922658138800150) (lf 3195163) (lf 3195163))) (node (node (lf 130303739076749) (lf 7379517376979811090472) (lf 130303739076749) (lf 130303739076749)) (node (lf 14631403723) (lf 1157559254048997388) (lf 14631403723) (lf 14631403723)) (node (lf 7449960523) (lf 9395404812) (lf 7449960523) (lf 7449960523)) (node (lf 3244363) (lf 115459727441956) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1368215) (lf 3391835) (lf 8781695104366632828964) (lf 1368215)) (node (lf 105015105904783) (lf 8855364989270316662824) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 141297310679060) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484301) (lf 130851279847436) (lf 16980484301) (lf 16980484301))) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 134152364916786) (lf 79724190736521)) (node (lf 30239992635415) (lf 8855419035764380090414) (lf 30239992635415) (lf 30239992635415)) (node (lf 134155184308437) (lf 909817289648668705) (lf 134155184308437) (lf 134155184308437)) (node (lf 1684415537855774774) (lf 9076870019049658892302) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736280084) (lf 9297942723055982067736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001528610987) (lf 9150566947541339553850) (lf 138001528610987) (lf 138001528610987)) (node (lf 122610245066955) (lf 1157536168196784198) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106302) (lf 1126035154961088532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104984289447) (lf 8043537107742221467678) (lf 128104984289447) (lf 128104984289447)) (node (lf 1515697) (lf 9372026971011221946454) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 7453223270889304653832) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 9076545766473557393434) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490069641) (lf 3309923) (lf 115459861659686) (lf 13490069641)) (node (lf 3288670225) (lf 8855220876281263800364) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 141302814277652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538449985582) (lf 8781325797102559870990) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5704687637) (lf 7379400274593406222360) (lf 115462277578826) (lf 5704687637)) (node (lf 135801968418967) (lf 9372026952319524274228) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 11141128230) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 801730896981164052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614550798350) (lf 7379535382582227583000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 8043744296414825070664) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1157555960211685458) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 8707601875600417259542) (lf 3285391) (lf 3285391))) (node (node (lf 1342130966965354539) (lf 9150404802561591132190) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14430101703) (lf 1157503178686709768) (lf 14430101703) (lf 14430101703)) (node (lf 1941737) (lf 7305676339897124077576) (lf 1941737) (lf 1941737)) (node (lf 3195187) (lf 6272640672762163413028) (lf 3195187) (lf 3195187)))) (node (node (node (lf 94568470151309) (lf 3457393) (lf 9224317884044176670758) (lf 94568470151309)) (node (lf 168229171789875) (lf 8855392013067104190508) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 1157552657650221078) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 8707601871202370748430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84628054252200188107210772) (lf 9297870665461944008728) (lf 135255500439656) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 8043744286519220420662) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 909820588183601185) (lf 1777753) (lf 1777753)) (node (lf 13946297033705294348346) (lf 1071947978161569812) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319057) (lf 9150512885654113337368) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 8855392030659290234956) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1157560360539963508) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 7748434234160559046678) (lf 3490065) (lf 3490065))) (node (node (lf 97318390292621) (lf 9150666011339979096094) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 76974471151628) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 137448081276936) (lf 16712081641) (lf 16712081641)) (node (lf 3162439) (lf 8707628904894762926116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11745239183) (lf 3506553) (lf 8707773023381373927466) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 7600959373956556062766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14631485651) (lf 1157552657918656538) (lf 14631485651) (lf 14631485651)) (node (lf 16712114389) (lf 108861181181966) (lf 16712114389) (lf 16712114389))) (node (node (lf 1270064576834273307) (lf 9371702677753190219800) (lf 8781695125257353756746) (lf 1270064576834273307)) (node (lf 32439015923739) (lf 9150485882748046737466) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564270233) (lf 1157555958064201778) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131196) (lf 15972810772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 161631833538599) (lf 9371765730346996776988) (lf 161631833538599) (lf 161631833538599)) (node (lf 12819226783) (lf 9150566958536455831630) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 909801896485748744) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 9224443976037650251798) (lf 3326235) (lf 3326235))) (node (node (lf 1433647) (lf 7379535391378320605224) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 1157509776159227918) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 1125976880844013580) (lf 7181262891) (lf 7181262891)) (node (lf 3375437) (lf 134151425392676) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 172045) (lf 3408207) (lf 8707755005684329529380) (lf 172045)) (node (lf 34637770711055) (lf 7822320299542938452008) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629963) (lf 10805690382) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892968591) (lf 3277179) (lf 8781596028473365381162) (lf 13892968591)) (node (lf 103915996995749) (lf 8855355985369596788782) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327672045589) (lf 1157562553523453978) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664330421) (lf 130851414065166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073901723) (lf 6641611576436974796824) (lf 9224435013918372233320) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 7896134307331279798330) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 17248600134) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 1071965570347876372) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 100067236446375) (lf 9371927859933582409756) (lf 100067236446375) (lf 100067236446375)) (node (lf 1056829) (lf 9372026966613175435342) (lf 1056829) (lf 1056829)) (node (lf 14967038111) (lf 1107960283042840584) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 7305649328194964455450) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1677860873) (lf 3375457) (lf 9224434976534976888868) (lf 1677860873)) (node (lf 7010555477762724118670) (lf 9150548923247225389096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 93469293232148) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574827) (lf 675618010907705358) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114910844559501) (lf 9371729694952907980816) (lf 8560235103986494619698) (lf 114910844559501)) (node (lf 65424633159703) (lf 9372062977818008420398) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907539) (lf 1157555957124677668) (lf 65427317907539) (lf 65427317907539)) (node (lf 136356019486902) (lf 945838390622994452) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 846764701413228684) (lf 7896017195049270280216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7010609527555859234970) (lf 9372026955618059157562) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 1157559257941311558) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 7305604289999667413014) (lf 1056895) (lf 1056895))) (node (node (lf 6789194545579406164104) (lf 9371720695450234617886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2105505) (lf 9298239996915272777818) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 9002749773083725561864) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 108861986488346) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 135251071254566) (lf 110512261243017)) (node (lf 11879702673) (lf 7896044227642150830124) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 141304022384660) (lf 5436465229) (lf 5436465229)) (node (lf 139654084812974) (lf 84671925010446) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 47832447049751) (lf 6641539518842936737816) (lf 135253487173706) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7896107283534492270646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068499) (lf 1157552658723962918) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979499) (lf 1044925280483049492) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8191075032088930599054) (lf 7822320290746845429784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389107741) (lf 8855419050058031251528) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1157555961688080488) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 12483657899) (lf 9371783745845017919518) (lf 12483657899) (lf 12483657899)) (node (lf 12101532535098593321030) (lf 10805641224) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2007205) (lf 7748434226463977652232) (lf 2007205) (lf 2007205)) (node (lf 3391797) (lf 7748380198661611896868) (lf 3391797) (lf 3391797)))) (node (node (node (lf 918828892453732493) (lf 3309941) (lf 108863060230186) (lf 918828892453732493)) (node (lf 12215287987) (lf 9150666019036560490540) (lf 12215287987) (lf 12215287987)) (node (lf 16174948497) (lf 1157562553255018518) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 91268994875406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 828750302635278472) (lf 6715371531134182948888) (lf 137454792163436) (lf 828750302635278472)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1157555957527330858) (lf 8120901705) (lf 8120901705)) (node (lf 139654890217658) (lf 909820588183601172) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 99517413531813) (lf 9150548914451132366872) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 9372026965513663807564) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 9224002615577585745928) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 129752439291926) (lf 3277079) (lf 3277079))) (node (node (lf 103915460059277) (lf 7895981175048344272936) (lf 103915460059277) (lf 103915460059277)) (node (lf 1486246156383649867) (lf 1157515273583230988) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136904835670185) (lf 9224434961141814099976) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 7748434241857140441124) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1171593) (lf 3293523) (lf 7748542328248197529636) (lf 1171593)) (node (lf 97318524510351) (lf 9150485872852442087464) (lf 97318524510351) (lf 97318524510351)) (node (lf 990906280989769868) (lf 1157540562485264398) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13429788193594314408012) (lf 9076563773175485513740) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 26939175854089) (lf 3391869) (lf 9224443987032766529578) (lf 26939175854089)) (node (lf 1098981675520925874) (lf 8855364992568851546158) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12544308438262711230484) (lf 801730902282879012) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827109511255) (lf 8560181040999756775438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250954395) (lf 7527055291976643887128) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001394393267) (lf 9298086856935755857978) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 17248878696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711701987074490430) (lf 1126010965704917012) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727649128487) (lf 6346436652957855711262) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564849) (lf 9372026969911710318676) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 84671522357256) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 8707601877799440515098) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3490145) (lf 93469628776486) (lf 4899282953)) (node (lf 8781505959783715618958) (lf 9150666016837537234984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 1056788) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 891790796242714638) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1946361877) (lf 9371873810140984098832) (lf 115462009143366) (lf 1946361877)) (node (lf 135802102669479) (lf 8855355988668131672116) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 1125990077601628196) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393833) (lf 1125982378402168852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 7600878297068635340824) (lf 1302559) (lf 1302559)) (node (lf 9224218816401005428890) (lf 8855355999663247949896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 1157552661139882058) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 6125057705276382412822) (lf 2105599) (lf 2105599))) (node (node (lf 8560118009301034123400) (lf 7600842271570151194654) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468220762757857351) (lf 9372081016405773746266) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 7305658325498614562824) (lf 1777873) (lf 1777873)) (node (lf 3375405) (lf 129752707727386) (lf 3375405) (lf 3375405)))) (node (node (node (lf 24740957921293) (lf 3260783) (lf 8781541983078813581350) (lf 24740957921293)) (node (lf 16174686381) (lf 7600977387255553949740) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157522970835828758) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033116695) (lf 7526983234382605828120) (lf 130855977467986) (lf 1252047979033116695)) (node (lf 9076653868811560468630) (lf 9371864823832450269238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1157560355305472038) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732002875) (lf 1125990074983677972) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270367) (lf 9150485864056349065240) (lf 270367) (lf 270367)) (node (lf 16980091067) (lf 9298276015816687157320) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 1157555961956515948) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 9076545764274534137878) (lf 3383707) (lf 3383707))) (node (node (lf 59926403964965) (lf 9371873817837565493278) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 1157554855733985288) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 111059801817096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 9224119724561060380708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863553039) (lf 3309943) (lf 129753781469226) (lf 43433863553039)) (node (lf 64325255864371) (lf 7600878309163263246382) (lf 64325255864371) (lf 64325255864371)) (node (lf 185823505580115) (lf 1157522971104264218) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407239156768852) (lf 9224137726864941989902) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972878685320454280) (lf 7600815246673852039192) (lf 135256305746036) (lf 972878685320454280)) (node (lf 12416524441) (lf 9372026953419035902006) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 17248436274) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 11945787412) (lf 2072701) (lf 2072701))) (node (node (lf 98967590600869) (lf 9372062965723380514840) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325111) (lf 8855392031758801862734) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 675614712372822024) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 137449020801046) (lf 3424537) (lf 3424537))) (node (node (lf 130304007577765) (lf 9150368779262130241576) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860593524939) (lf 1157552656979132428) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742795) (lf 7305550241306580729868) (lf 7315742795) (lf 7315742795)) (node (lf 3539273) (lf 9224173767756588924964) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1237135) (lf 3359063) (lf 9224281854147646013476) (lf 1237135)) (node (lf 105015105904807) (lf 9298077839840896450600) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028331806791) (lf 1157559254183215118) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788191944845393964) (lf 115458116829196) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 127555295051826) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 9298113871936450363438) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 11006910500) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537923154006) (lf 8781695092272004923406) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 51129237069845) (lf 8043564126041450856472) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911276699) (lf 9298122885732774887482) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 17248977012) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204310388959) (lf 1126029657402867732) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97318121824421) (lf 6862945487022662680606) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548465) (lf 9371927891819419615318) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 6567779555349635563528) (lf 729169) (lf 729169)) (node (lf 3211559) (lf 9224110711864247484442) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 9224173768856100552742) (lf 40134926082057)) (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491851) (lf 141300800765972) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826438094895) (lf 6124994650483552600078) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 5829873772398985314328) (lf 134153707094086) (lf 46732801155093)) (node (lf 135802505322675) (lf 9298086853637220974644) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038939215151174) (lf 1157522971909570598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 1071941381091704852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 9150404799263056248856) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094124077) (lf 9150512912042392404040) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1157562556744679498) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 7453223278585886048278) (lf 3187075) (lf 3187075))) (node (node (lf 1342104577880981547) (lf 9371729702649489375262) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118211393167559) (lf 9372081032898448162936) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 9076545756577952743432) (lf 1712289) (lf 1712289)) (node (lf 3506477) (lf 137449289236506) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 9224281855247157641254) (lf 112710479126669)) (node (lf 32439284441139) (lf 8855364991469339918380) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 1157533965952270358) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 7453223274187839537166) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429905047) (lf 8043492068447412797464) (lf 129757942218856) (lf 14429905047)) (node (lf 8120639543) (lf 9298086854736732602422) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 11409825834) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243499579) (lf 891803990382395412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 7822347312344609701912) (lf 1319071) (lf 1319071)) (node (lf 12684992669) (lf 8855365009061525962828) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 1157559260625666158) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 9224137731262988501014) (lf 3408145) (lf 3408145))) (node (node (lf 90671650296583557193433100) (lf 9371909846634584522782) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296258696) (lf 1157562552315494408) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621361844068098088) (lf 130851011411976) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506497) (lf 7453250307880231714852) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1216014783430656015) (lf 3424633) (lf 137450362978346) (lf 1216014783430656015)) (node (lf 64324987412501) (lf 7896044228741662457902) (lf 64324987412501) (lf 64324987412501)) (node (lf 119861130461395) (lf 1157536165243994138) (lf 119861130461395) (lf 119861130461395)) (node (lf 16980582645) (lf 9002812826777043746830) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738724379) (lf 8855193843688383250456) (lf 8781695123058330501190) (lf 50031738724379)) (node (lf 33539064422427) (lf 7527172404258653405242) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 1157552659529269298) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 14093533204) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1324087980348211239) (lf 7379454319987958022172) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12819292335) (lf 9298122896727891165262) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 765686706262409224) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 9224317875248083648534) (lf 3244315) (lf 3244315))) (node (node (lf 8707709976289488486564) (lf 8855256902879259574312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14631420107) (lf 1157562552583929868) (lf 14631420107) (lf 14631420107)) (node (lf 7449960491) (lf 891789696731086860) (lf 7449960491) (lf 7449960491)) (node (lf 3260747) (lf 127554355527716) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1630359) (lf 3490139) (lf 9076843009546522525732) (lf 1630359)) (node (lf 131404458746027) (lf 9150512894450206359592) (lf 131404458746027) (lf 131404458746027)) (node (lf 43435743043599) (lf 141297579147284) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 134149814779916) (lf 16980484269) (lf 16980484269))) (node (node (lf 97316511015053) (lf 7895918111459421437968) (lf 135251876560946) (lf 97316511015053)) (node (lf 65424633258023) (lf 9371927869829187059758) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 909817293339967524) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 693636807732150292) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736280076) (lf 9371729699350954491928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 9298140900131284402234) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003676356819) (lf 1157540566243360838) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 6125012669280108625942) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402121) (lf 6420241643651337650206) (lf 128104447402121) (lf 128104447402121)) (node (lf 1515681) (lf 9298276023513268551766) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 7748371176069194350600) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 93468823470106) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11342651529) (lf 3342691) (lf 127554489745446) (lf 11342651529)) (node (lf 7583703081) (lf 9371729710346070769708) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 141303082745876) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735759) (lf 9076473702282449567758) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 7600761203478323494936) (lf 127556905664586) (lf 1237015)) (node (lf 135802505322663) (lf 9372080995515052818484) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 17248337958) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 11006148628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 7600896311467144855576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094074909) (lf 8855401035659521736776) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1157559258746617938) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 8781388851895389683734) (lf 3318163) (lf 3318163))) (node (node (lf 1342130966965370923) (lf 9371765731446508404766) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 117661570236615) (lf 141296371138568) (lf 117661570236615) (lf 117661570236615)) (node (lf 2007273) (lf 7748398197666958622728) (lf 2007273) (lf 2007273)) (node (lf 3227955) (lf 6567788577942053109796) (lf 3227955) (lf 3227955)))) (node (node (node (lf 112160656195725) (lf 3482023) (lf 8781713119864653971494) (lf 112160656195725)) (node (lf 168229171806259) (lf 8855401020266358947884) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 1157554856673509398) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 9002749776382260445198) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84628054252200188107210760) (lf 9371657641756916432920) (lf 137454523727976) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 8855401025763917086774) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 1157536166317735978) (lf 5973401685) (lf 5973401685)) (node (lf 13946306040904549089338) (lf 1107976775717404692) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1351717) (lf 9298086838244058185752) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 9371900864724097204300) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 1157562559563251828) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 108861718052886) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577771) (lf 9298239963929923944478) (lf 130304007577771) (lf 130304007577771)) (node (lf 50033081294923) (lf 141296639574028) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145161) (lf 8707773004689676255240) (lf 16175145161) (lf 16175145161)) (node (lf 3211591) (lf 9224137738959569895460) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13892722831) (lf 3187075) (lf 8781559999676346351658) (lf 13892722831)) (node (lf 93091568025196665124454420) (lf 8855337970971087274030) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 1157554856941944858) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 111060204470286) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270064576834289691) (lf 6420241640352802766872) (lf 8781713139655863271498) (lf 1270064576834289691)) (node (lf 67623924949035) (lf 9298059835337991585850) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711884953) (lf 1157559256599134258) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 16375513108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059377319) (lf 9297996768450533867548) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 945830694041583624) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 6125057707475405668378) (lf 3375389) (lf 3375389))) (node (node (lf 25841409253391) (lf 7600896320263237877800) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458444) (lf 1157515273717448718) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1941613) (lf 82472767504396) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 135250937036836) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42960f1805c99f31ce439d87631016474c06547618c2e032c423887f0ec118462f686168b2b0a5c151838885ef00a40ff85950c220bdc8ad46118b2a00a4013813103fe05d414991df05ea03dc308826b19f11cfe237880f0cea1cfc4334cf98052009c0ff8175053a1e8e0008e108c2300a401381ff02ea0a4c1358029004e07fc0ba82a3052e0a7404781550006000400291d9214a04843c087450fa20e24394872d191e07d467c85f1037618443d191db90fe211a852c113011a00142a6854f23b6478485285fd037645941f451e180be102c84c50a5a14a07d47f251d9822647628efc595005207fc8add15b036d477617a826aa3b717c40dd87a30e6e211c30b45958052009c09881ff02ea0a8c14b8113011e0554001800103960d0c2ca81210f021d143e8838917ba4766046805c8b2b04c4013802903fe05d414b82a3068600140008155011e16541c487d10e8a1ec40ec85f123af27c40bc51d5906e16ea8e9c46f096d47463b3873d0f3605e28e7c7c70f921d143a387d10f060e248d7c595024105d60ba80c9175f1e6c596c8510ecd2c7e39a87310e5e2e2c3178b84940708041048c02940314248d646d98b6a0e9c1d2805901511b36398872f0d9a1b3c36a86d9175d27f639a8733140627f42e68a008d9b1cc43978b1f16421b345964b1f8da61b1c58f40b982e21cd4398872f074a0e4c05c91af0dce0c843228647010e089a8dad1b50761473641287e4a39707fc0df47918f221e528d8c00f035d1eb639a873323611d063a087aca39317f48e3c3eb22ca06fa8e2d14d0761470e3a0879ea3831e7c8dfc3b5237b1d043f351af817205c439a87330e621cbc2d585a3235e1b9437391950c8a1a84351850105ea14c4209849f052610cc8de825f0f7e1ef468f87390fbe0ed28deccf5235633c28d7c0b90e6a1cc439785ab0b460e6c1c986450c8e1b94373841303fa140417a8327044234648c78c6f180a46bc29891b7189e46ee09880ff00f21dd48dcc8830ea146de2da85a30a4e007c21e51a5883e46928c9d19302f9463e14f918f231546d63f288250f392bae39a87330ba2174c57551af882614042938433235e33d28d9d1a9076946c62e885d3173146be67891ad895646ae1da847123531f7c8d3c883101146962f7916a8feb21ac3fa40b98e621cbc05c86e48f4f17ac2dd40b98e621cbc05c86e719de0c843d38d14a34717dc8a047a785ea33642fb87a6a23744bc0dc47a78b7620e439d87a7223633628d0c11501f92b4e31b862f15a5467e14f919d89561efa8cdc5cd1a8d4666412880ea2af455c2dd51638cda45862dd846f22af20ec88cc8511019445e39a87330e5e2bcc575862d15a905de0bb89f18b761e5c44188368173445c28087330e621cbc37382f501720a4c14f86a31a3102e605c91788f7f11c412f862b901e20943e140b98c561ccc397825f0f861cfc4078d0d08e202e424f86a08173097c3e1873f101e1efc39d877708de11c44f88c8101fa02e462049f182e209541c983a1058e17ac68c84ab13e2007c6914c55841205f24f8c25502e21ccc39783a507420e6c2e185c50b7a0a340d489f122ae27e434789fa93e30e841d28171035232648b0827513e118ae12a81710e6a1ccc39783a107260b14351919b22f2097c3de87c30e721cfc3cb880f223211c462a84af02fa18ac6ac51198e6a1cbc69e817d0c5718d43158aeea22f14040b887310e5e149c37382f522320c848ca91172332007c8cd916322f1466e14f918ca2c7464c8b185ef0bea353c2e285bd194e351c0c6817aa2c734cc2f58d3102f617142de9162a33346646998d35053e465c12f85eb0f7a34c439c85c50b7a1e5c8b1817aa33346642fa8d14a333454c1f591971ab210746945197853e45e62dd917904bd445e67e8cf30bea14048a98cf319fa17d488b83eb0842006c60251958e661cbc1d083930d421a8c26682c4a3271e5c39c87bd04bd46461fe918084b309648c7c17d224a1ef28c6c29d18c9462e14f825ea31320ec2dd479190fe1e428c3d183230b45e42dd518384ea09728c0c5ef22b945fe89587f4a2fb09dc8bdc5bb04ba45e641d917790a21f028bac03d015545ce0e59171a25e06f28b7c695154d45b63498b88a2d7454c1f551698b76107441e9167a2be0faa88cc2f5223234528b2c7ab22bf20943fc5119a232457a8b1cca1031a34ba8b0cc99031a343a8afccd9223a1e9c39d8839222616ea8aed15307d1456e3d291598e721e5c0bc511982e20e4c1d282290e661cbc2e185c50b7a4464351829319b245561009129223944668aa9119226317dc8985157995206346a4515587420e940b881a922aa346468b86af1a5e338c2fa9130a2ab1cd4399872f146e28bc31789eea2a744f43fa5151852605f28a7c3b5229b450c3f9514b8e661cbc26586a0a2930a9c0bd51478b760ed48a2c8372287220c3ef51418b7644b40df513f90d61e9a89ec73b227720e42dd51398e721e5c0be5137970218bc5bd51358d420af426951338e8220fa898d11b225f16ec896c7a7225721ac41c512982fa449e3d2912591061e5a891c41d0769448663082011899447e39a872f0436191a88ec2010bee06fa88dc201037d4466671818d1919445e67e8cf319e217d488ac41d07d5444e2f585f719c9444615d86a2a21f16d42d883b707a1) (ReplayFast.packedGroup 6 0x60c0a2899d07da266a3eec7a50f521ce439e87630ef2032407f87678526477230cc56b02ea044c098806901e202fc015802700520234001802500ba07c40f687dd052603243b187390eea03fc17a826905c230c476a8c2d10b115ae3b385070ad601bc07b8501022604c407880690c31309e6138c29075118660468003000a017402f81cb07f2186475d85fd07ce45940de4619811a017c1fc805d017e009c0148003004a186414980c90ec61ce43f983e7187317f4771461984d6099c30a8618986b17c486047678ad603dc0ba81130262009c046800500ba017c0e5876711020a4c06487630e721e947e98ff3037a102c2f88ff8939317c40de488183fa09ac1a58ff31f82102c0fb824b030d1d9e089808d00ba072c2b5806f01ee140409880f1017e00ac013802900d2000c01281f50fba0a4c06487630ece1ce439e87a50fc63b8c0de82050be20ec486090e1216610cc1fb485985660ea23eec26b04ce18540b382831332230461687dc908f06dc75d481782b61f7627e80ec8c330a0c30c816708f611f446084ed0ec3056c07647518be2404239bc0031de915ae2a180f702ea044c0988027012205540468003000a01740e5854d036e1e9439c87510ec601e406580c9052615aa387c41f215d15ae24f856b082614041fb870f0a0e107c23e826b04ce18647e38021200918661a581ed05063c4461c8c3b0c311c3e39b826b0e1e099a39bcfc5193e00848f090028e1f0d2c0f682831e1e30dc61a861986320ea230ac15706e605122ccc75111061fca2cac5ed0de216422c9c7f51015164607f86dd0ef6209444444a980f2081c3f043e587d633e43f982f50e7209ac3b1829301910f7e1a391e882eb05d4183c00305ef00046fa42a380f20a5e3cc820790d61d4a0bac029004e04c41ef82f7022600ac0478155011a01a442c817503fa0824103806f054616441838003000217e467c83eb06721fcc3fb87390e7a1d8c44380cb01920a5c8d791e90e9e1b6c44b87270ae61c3a183c255004e044c0aa808d060e0f941fc805e894712a4251859a860f000c00087f30fee1ce439e87630ef20c1a2c8c5010a0e142c014802707be05c405f808d000a009402e854d03c60f8480d902d0852008a2a6c0031dc510a6265847c854707f412a811301e202fc00180050b260a8c2ff84290bda017402f81cb07f215341d88ee303c6077464c8ff11ff632547f98433080a072432483150cc605142ef89c88a9b000c00087dd0fbe1f8c39b87390e7a211c3ba876701fe032419c82970a9a47a439686148853095408980050b2a0ec4214805d00be16640f185910391166683483ed20ee41c483a87110c99165600180010fbe1f8c39c873d0eea1d9c183c0ff01920ce418391af085722643e543df854e1d82151c50102e2044c05f8003000a009415183ab00450a8e02e82a303c63b041ef8ec28853017415181e308523fc41efc3df07ed10a680b83e186420722151d06720d20a8c1fb43df88663fea151c43320e105d617b81130262009c014809102aa023400284290a860a8c1c3817502f21e643cd873b0e7a1d4c3b38079019615ac1f0842b0b2505d6014813122b210a40148027026205d4153829305ee044c046800507be164c210850b02f21e6c39e87670196127c02e859503c607ac8129023096e409a2cad07720e212dc83a43df80520f7c423873711011646190900087bf0a8c1a382f702620f7a25bc7110d550f7e0028001000605540478029004e05d48f28113011a456a151c4290a860014000800302aa023c17b8029004e04c40ba91e505460a5c0898091011a47a48d781210e9e1e043c288170e8a1d243e888010b2a1cb425b81790f2a1e6439b873b108e1d4c03c83df07c218642c944b7805204c48ac872d0b3216440148027026205d41538091011a000400283df11021cdc42386150b2612dc8e880ca896f107c28384b691031e540bc43df87be0ffa214c155011e0bdc0148027026205d442c808d110210a48acc0790ea61cec3cc817891030a8c12a81130006000400281790f2e1ce43ba80ff067246bc3a787cb060e17b42fc859380ba017c8f181e303d63fe2214c029026210a419c91de88530bdc014813110b2477c000800302aa023c014802702ea46bc3a78897102e1f2c14b82a323d20a9c12a830722b210a421381790f2e1e6c39c873d101222043b386db01961c9c1c487d10e8a1e0409085930a92474a8acc17505460a9c8f686db22b222028f6c7270aea1c3a8efd1df01fd47ae393870ea35f1dfc3e791aea3d31ca42a7838902421f448f3c8910f011f5639686530712217442f87d4a3cb0d0c0eb87b10f6a1d143a487d10f0a46be8d7859490b30bdc09880270052216414e8760a3c741bc0fa840b1fad21660898005011a216267cc0ff0ef21cf43fb83ea90b301747f081e320c51d8606487670e7a1e6c0bd4611912221622a6c00300020a9c2ca87cf0fa21d3c3a287cb102e225c3c081210b1e164c2a185490a9a153c387861107621d8418380ff0eea33e43bb47618bda478c25b8760a3c711bc36d88079016201643588848c231f743ef87370e72211c3ba80ff0c220c1a215c5ed0bd647842158805100e1d3c3a28827103a166c251850ca3c312b4252850d0b36206c44c8826a2b7456c02f51dfa2b21dd28adc3f90c2d)) (q (ReplayFast.packedGroup 6 0x234c244c5690911118e1af848e870f07040c08226854b0e7c05f80251f79051639582810f8e1d143e8887507120a9435840c982ea04c4078802b004e00a40478091000200140129133028a22dc46088cd02b203241c5838f07260e1c094855f0ac6159446988cf11ba1edc0b388c3068a118a3dbc2910b7e06c2231c54523c2236423185e50cc617fc3db47d788ba123622183d50bca191a1ffc1590ac6016c095438781920e2c0988027004a000400181550122023c07881752266051445b8159118e04a429d85590abe158c2b288d711a6233c46e83870e5219b43eb86d10dea224c44a87470e922054400848d0a0e0ffa244c4df08d6166c24488291122204a3ebc35d119603ec1b783750eea232446f873905a61c9c3b1838901961f5c26f857310071d2c417859a8fff0dc440188ca870f1514064835d028a009400081550122009c015813102ea44cc05f8387066a232c07d836f06ea0dc43ba88c911be1fdc39c806f0ec6032c26f85730d2a166c41388290e9e1d1444b87ff23d61c2c1ff85f30a1633e2401c35d06ee0dfc46488df0a971c9c24740c98262009c0128005000202440478029005603c40ba9133028a22dc0ac88cd118203241a981290ac6159440188cf11ba230c1a2854aa3c3151430587b6833b115c1dc8c29033a0f528eec59f087930a61dc80229007092c0b38c2881930094002800100060554048808f0052009c01580f1026205d48998145119a230445b88c701924774199835706b6230c46e854b1006233c2b191df11a619b475f85c71dfd477e75f85c7093947760ac81290752158c2b2824b119e237446183410a95200e26e84ef09f613d446a88db11a60b6c33585470709152e2a5860d0f6f076420087b71062200a8ecc7cf23a7226444b40c980060014392872f0e621ccc46f88dd11b60d0433482db05021f1c3a287d107120d8c1b480fb0192473e3ba8ed391061d8a613c34105b612ce33484b2828b009401380f102ea44cc05f806902ae05140a3837d071616742c581290f65308e486806f1289265e348869512cd264e80d8507202d123e19a82d304ae0e242478278932322443e3498f923e01bc4b0495b921201bc49748bf835e00841ec4847920e01bc49247b3917601bc45f44b385020e24247c7c711221f421c2c72b091e204c3a2882910ea166c25986b082eb04c407880bf004e00a4047815500d2000c000800502ea1b141c282d1071a0e54645884711820ba417188c711920cfc7688c3906560cb412a81b304f21f248e7874706ca1ecc46281d70382230a423c395071a0b4417582ef05ca3b4c4cb899513260cac196833f04aa06cc13c87c9239e1d1c1b287b31322075c0e0898e870b000c00083851be91dde40583df90d61dda1c2c025004e02fc4ad813100560014000800302aa00a40ba9133119a23040478c2706ba0e2c1c7884723a6069c0d88c2305220a2c2e585e70cca0acc46d88c905ae0e141ef88d30d0e23728e9c08d026202fc4ad91331182044c0b3805c908f009400280010006055404780270052230401588cd07260e3c1c5835d0d8a231c19f88470362179c46d82db07be473c14088dd0cca19ac37f855d11a5211e089808d00ba009c0148846870b13942a4848f102620543a2874710ea1e0c35a83850241309e012802712b6044c61351d1993232541d451af8602418a613c027005223040468003000a3afc852805d049607c436280f1184e0cb418188caa34f085c0e441758002000c0ba8df4a2cb0c64159826a81cf02fc073515b8bce1b0a8accbdb07512f96125835102ce2f9c5f283a8a26702fc75d4ed1867e3b42658c36f039132be6578cb1075140960ad87610b620ea2802c12105021e0c43c87c882eb044c0468003000a1f740ba4fbd85de334a614c5e10361256e078806902ae05140788c2901ee256a788c16706a20a32769c33905a20bac17782e513262654768c25706be3b0e8e7827882eb1ea40ba91d89d8317142064ebb82b6039a4adc39100d2051c1be859f0b02162c3b0891700de256a645c157028930a61c88069028e0dcc1be859f0b161d841f2c93f00de242a0bac3e502ea04c407880bf0056009c0148069000600940f88c29071a0e7c19381451872322c0cc88c119a7266465ac4fd01d130e64cb82ef119530a60f681f107ca04c407880bf004e00a40348003004a05a46148c3901ce3bbc77188c105fa0dcc4744cb3883e0ec2645ced305fa3b423c3c78707121d2c3eb4c3b8ac21c0a61ccc29028a0ea446085b10ec130a60ab815b118126b666a8cd30751267638a864690b332cc65a83a8908f05a446047f7935a205c46243e582260234001800507ca1f7602e81e31d7d1ea600180051d7d1cf68d387628c331de42b5c8510f510f962b58175022604c4013806900061f7430c873d00de30e41f2473d81e202fc0138029011a000c002873d052603243b187390eea1e943f980ff05ea09a44ce82e103960d443fb85fd03751fde7de8c8b191a0acc0a2885907511cf6046800304d60bd407f87790e7a1ea43fb899d05ea000c00281cb108d267603383f918720fa24cdc76b226616ea440c0031d852166121824b13211f7630c856b02ea044c09880f1017e009c014808d00d2001402e805f03963f4c7f98c951f82102c7fc85f10fba06ec03788810566) (ReplayFast.packedGroup 6 0x1ac488456786ba05543d988470ace0cfc08c84fb0f0247843a282db0fa20e223c2c5bb225a06ea3bfc37f06e20ddc8f48cf88cf3194431d45e5818e24ba2b3c393071e0d740aa87b3108e0cfc08c87810e8a1f441c482d305b6256c8f085e70d820afc0d74543819212260018eb0853309141a181190efe1e043c2874f0e8a1d2444b87d10f6a075c0d98227045a05fc31286431256254c39391eb05320e221f2c1ff02f10a56464806b1211050e05f80251d75046e06480bf0056009c014808f0122055403480030002001401281570912050c168838d191605342b385810b0e162c2c6811b02020a5447e88f511e623a439383630dae0f9417382e111f22394347833509471c2c247d1d907110f9647e872711e6239c34a846311ca0bb4184c6a51e010a562d083a1073a0e340aa806905d20b8c1788cf912de0a540c0822f044e071c32285e50cc607940d5429582aa211c4ad846307c9046e05f806902ae0e340a6858d0b0e16042ce856707420e540aa8295117223f447a88f30e4e150c152811b11e21dfc3c0874f0e8a206c414859b0946138c28788f90d8a1b2433c88fa852b02fc0348157071a05342c6858b0b02322c168808d05d20b8c178896f052a0e741c6810f070e1ce214ac155131e1ecc423895b067e0da43c38ec28287122405f802b004e00a40348025091e0de41be814311d6238c03788ef0772061c0114143852a123c1c0837d06f20dcc1c9838f06ba12240ab80bf0056009c047809102aa01a40018001000a00940a1858b028e040c1848953127a24344958cf912961c9c36b856d0fae1ff42dc84dd1286253c34882d704d61c2c44b874f0f9e21cc1c486b1066e19947888900928713dc2788947054a25223fec56d0e4e116422a894d128618bc29f870d112e1d3c3fe88570802194c30585cb120212360b381b08613115c1dc848c82870a54247838b02ae0c242ce81430251308e0b58f948613009c244848f06fa00140018155011e0dcc1f2837912b60e044c7872708c6211c0158c23052a0e4c0ab80bf00d200040a38103061213bc27d89970d4a05ac7664309931e256c04683091be64784351845d0d2237ee7668dfb1da3059c0304df38b721f5e0928df48613179c8ad86c10d021aac1dd847b09a50a56247838106fa0de41b9839306ba12240ab80c90056009c014808f02aa000c00087d711d622e447e88e911ce238c393833900de0464477877f0f02162c22b874f0e8a1f2c3e8838905ae0a5447c830909f61b5c36585b911ea155c47d47d7891e0e041be837906e60e4c1c5835d091203240158027011e055403480030002009476891e91be6162c3eb4df387020df41bc837307260e3c1ae8df2a3d322f44a9893d12561c9c19c81190efe1e043a787450f961f441c482d7052a253c18486c50dae1b2c4a589510cf6155c37f47d7811a000c0008005004a0ee43eb91e29be70554046895b1846263c1f287b30e4e0ce408c87870f021d143e8838905ae47842f381b102ce017427d915b051237ca8f0c95d00de246a768c48f07020df41bc8373091200ac013808f02aa01a40018001000a3b4467c858b23c133e667c8952a3c302fc0ab91e1028d1f5e3eb805ea3c3115c04680030002001408787390f6e0ee421e47b787da017c3db4edf8c8e110a768c15512b60f943d988470ec70b4c768448f8912055c05f802b004e00a40478069000600040028025191605342cf85a10b46161c2c5858d091e04043b1835307523b7c47e88ef00de238c12488f70c5a191477e4edf86a60ea405f824518463b7c77886a103060b32778c67f22b53b7e122898f06a6256c7de899704d60a2c0cb86a91de20a7476f476382aa478447288fd11de23a4393806f08c6238c47381850ec547868f0872712de47a44a951e182aa47846118813105f09a441751e182aa47a48f78245108e0f94231895b04d247828f7c3a9024637d28f4c5e707b21b0435580210ec709a4162448f817e01a40ab814d0b1a161c2c085a30b3a159c24480c9004e00a40488155000600042478763117223f447a88f30e4e150c152811b11e21dfc3c0874f0e8a206c414859b0946138c28788f90d8a1b5c364868111d223ec1a486fea3cb01748f1c16b1be11e1e0aa898f0f66256c08c8369052a1e1a7dec5e70d561b02247c0bf00d2055c0a6858d0b0e16042b384890192009c014809102aa000c0008fbd12de1d8c47288b911f223d4479833f091d25be393872b12dd478635082c8891f150c08c84e3091d44ce3a688328ec70004001808d00d202fc6458157029a168c3b18581021d3ef605f806902ae05342c685870b02168c2ce856702aa3ef447288b911fa23d4479833f02321c9c2a1877f0f020a943a7874511e2206c41484a30a1e1b1436b86c911d223ec1a786798cf21bfa7dec06902ae05342c085a3191602343b1810e99f31c9c409482f82fe0b12409c92b1246118c49e47b782d237c23b1c1570e72092c1a583a88e7301746fa448982ae02fc034802509120e340a6859f01d1159608d848f8b361e0444888288913055c07342a58a7a12220bac7870231032605f802b004e00a4047809102aa01a4001800501e204c40ba80c9071a0e541cf8c8b054a22dc46082e905c60bc446388c911b61cac23180fb0eea1ce43b180cb025214ec2ac855f11ae))) (q (q (ReplayFast.packedGroup 6 0x15d41b482d70d2218b48f588970e9e1f3c42b83890ca60d142e5848d11850d763b088c9048a0d4c0ac83a906ba0dfc1b888df119615d425988db09c71a4427143398e4e14f436b859b06721c2a271c6a31e0112ce39385e722b61a0436086650cf6234c34688dd07ff0cec365854707fd0e0e2cd91eb0673474c413419d82aa023403485670672167c2d884ef09f613d446a88db11a61cac15288d7033a0e1c46d88d511921a4c2598382833b0d4c0ac819d07510e0e3528383020a308a259c45704fe0ee46fd871908850ce619c83878772060c011433985e6235446482d311b61a4c19c833f8e5e1a94622433991920bcc46a82d311b61a4c395845702b20ccc46b82a511a6157c2dc858906110cce0ac854a85a71ccc77840cb804a001400080030122023c013802b02360464073815500d2032c09a813700da0ce419f84dd0b6213bc27d84f509c6128c3b0824502b212cc499896712c60b4c395866b08c605144a08333070d12ce1228159018e24dc498872b05b613fc33582a507520e1449a85450f6624b2251c9590ec2179219fc2450a8612cc22b84a305e61d840ac833f1266259c395846312820d341b883a90e5e1a944b5869118890cfe063893709fe0cfc397893b0d4a1a3c622433f82b20ea41bf8371127624a4347833f126a152e2ac87fc89ff0b6c395833306b60e2449c87d10cd21d143e38280896709140ac8761125e0b4c2a584ff12ba1cac231893f069a0ea439884b312bd152e1bf837112c2152c49f4543924a0bcc271c927018e1d8449044a3848a13fa19cc06b017e05542b3890708ae0ce426e85a709de13ec27a89151236244c39582db0cd60a941c289170a8e151448e890f06cb0fb430e840c8673115c0358137026a05541b2891b0e560b6c1798915018e0a5425183390e622474259c34109650ce60ac83390b71128e2ac855f122e0a94489433989c60b6c395857d0b12245c48f868f067e242c19c824b04a223fc48c833d07121f3c3e887d30e9e1d143a388970f6221dc8f581d90ca21aca19fc2db0e560cfa065c025000a000c048808f004e00ac08d811901ce055446384a303fa09143ff87611192032c46d84fb09fd032e08c81590236009c04781550006001439582db08c6150c4658079069a1d4c1d4873b0e621d9446e80cb068219a427181448ec309140bf85e1035d150e16d872b02b2118c465834d07521cbc398873511be237446c83690d220d04316848f23d913fe39985e722b6171c0d844a3918e02fc0aa80690ace0e7c26e84ef09f613d446a88db11a61cac16d866b054a0e1446b854504fe233a1ffc70b0dea225c44c888c873f115c1dc83d286cb115c2f383b907b10d0e1ff88ce867f0cd436b84a2867305641a6836f07510bce22b83b70bc20f62073c15901cd05d61bb882e8233046c064802b004e00a404781550006000408c82d102ea0ce4475899912ee0bac179813513e613fc507433985a20ba417782f11246233445e8543129d05d608c839d071a0b4408d80c9017e009c014808f02aa01a40018001004a0d941cf88c1117201ac09a806d11c623bc39c817506720cfc1a188e911ca238417082ed0382239c11680c70c8623cc2778583076e1a8c26c473988ae0e841ce87270e561cb447e88f911ee190c2f1c5e30cc10e7e1cf8565817e32d21b2c11905a2046c0648027011e000c000800505d20b8c17782f106ca37d404680690fba0e741c6822703323afa1b2c155052a15940358365116e231c27f88da8acb231445d89071236150e09a84ff867e1cac0ba429980de01b446241198236032405f802b004e00a40488155000600040128119053223ac4cc89770ec204dc26e84f909fe281c50785490e56159214cc1190236032405f80270052023c0aa808d000600040128817118201ac03688e3053237d21c3c37107510a660018025017e205c46088ef1d62115c02f829911ca0e1c1c8839306e20ddc08688e70afa155406385b909de23ca1c3c05d06a2090c001800502da1e0a14cc8b900060004002829906e20ddc474876311cd0a6602e82430e7204220a1c24303f1046608d80c90056009c0478155011a01a40018001000a050c2a18119119a22f40358135026e01b44868945070e2f7c5ee8df117b60a641c5877e8533091414c87f7075224040f0834b044e05fc40947f785322f944804387848a01740848371070d04662a1811b011a000c000800502321fdc8f1838b00ba059c145831702111ff62be85b88acf159c3c347f7823202340018001000a1fdc12591e48fef47940b383510f051f260c081a68f6f2fac5f683a88f6715f422b8393072215541f685b9088210f41e68223035d198e39a86628e73000c3d9456780de01b43fb41198286150c08d80c9004e023c0018001000a009408c856706e204222b3c08d00d2042c084873906ea159c22b83b90afa1edc21e45678ace1c9c4c741198286150c08d80c9004e02340018001000a046412281090e721ece1a58c31185a0ea208cc08d0216042439c834b04961e0c08c8bdf22b11e0e6128c2107510466034808d00be09fc1a590a503ea046213fc45d077215f413cc3ed087904662aa845d02aa1ecc423833f02321e0c3a387c904f20954194852d081909e613c827f05b619948f0873309f6456a3ebc37f06e20ddc67c478791a2) (ReplayFast.packedGroup 6 0x182419c8a42866b1cc43978af50e662bcc56d86670e6a2bbc19989fb0b9e0bcc6a285bf1aa10cce1ae80250b6a16c419985cb07b50cce19982f30bc23512199c35d004a0bcc397873515de1cc457a85b50b6216ac30483ff14860ccc454841107b6012c02d85cb12fa04cc56d8335073e047a19ac35d004a1cbc3998af30b620e9c1d084eb0669047e398872f15ea0d1c2a7873515de114c12081550e662bcc39283a7023d04ce398872f15ea0d1c2a7873515de114c12081550e662bcc39283a70cce139408fc6b510ea21dc3a287470f021d64415811f012e166c078813300d200a44df435d8b6a16c41ae85cb07b61cbc39a8aef0e662bcc1ae85cf008627ea1aec2f30e5e1ccc579873515de1cc457a85b50b6216ac1d383a108c618243038a43159e0ffc1c384110096016402d88a912fa0554120854f068e0d743ab87450f02047c090836509d624ec1c2801101d50ffe397873315e616c41d383a105be0ffc19a43878e5e1ccc5798adb0e622bd43338387179a16fc5e943878e5e1ccc5798adb09ca1cc457a86670e4a1ad443b87470eb21cd457784630c0e2b3c3048a4305e616d42d5838708220d760258059115205541ae446385e6344a1ffc2dd05be27ec023893a873f199424e4387847e09044fd804511510e162d883a7074203ba1b2c0f105e61cbc3998af30e6a2bbc3988af50e4a16d42d885ab074e0e6c24e81290cca25f435a833f022a21dc30486070e8e290c567875908220164454824106bb114c04d435b8a1634b21a1c3410ded0cfe1a3854f0d6a1bdc19ec8751122223a19cc333115200c419ac0ef12750cce2da83a7074a016405643099946002c61e42f185e22aaa179c5c305e61cbc3998af30e622bd41d0839b0b8a0a3455582998cd233fc14c8ca885e70e841cd82670b8a0a42178c16705210bbe3338d1685af31143578c3c839b33945f881cd19490b4e2d883a7074203ac00880ee85a316ac1d3839b02590a961cd839301720caa14cc27318850a56191826a84ff17d42dd419d9a5610746ad414593e205f208dc7310e5e1b9429580b882331e7c8de83b281cf0e941c980210036089a065c29d232503261d28393003a005c11340918496059c0d3408f8b461cbc76f40298726168c0a540278056009c014808f012205540348003000a009408d811901920b441d080e701962304475806b00da238c4778739028a23c416b84dd09de13ec47988f9018e0a9447388f505c2239433583850a8a09fc476414588ae0e840ac80bf0abe13d42dc85830671032e07380bf02aa01a4171829505e601b4065892b033a2512065c2f105c60ba416880cb06120b4c177833f1266249c4b384e50cd6051419e8341120a25a414c83350382250214cc39d072a0e3414c42d385e20b8c174839d072a0e341688925125e25744ab872b09ca19ac2318145127e0cf41a0890305a6257a184c49f018e0cfc4978921126e1394335838508ae1cac29d85470a8a0d7449c836512590bce03482f105c60ba41ce8395071a0b440aa88cd118e232446d872b08c630e406588d309ca19ac0a2833d0682230c46e82d383820a6611381990c3e07da14ac2e301ce0a6414a878705a601ac063890d122a0bbe27782f285a7039c14c878705c60a5417882e907420e541688155119a231c46d872b08c630e416988d309ca19ac0a2833d11860bbc27788d5054a0e1446b8545020a0d0a177c45705e60ccc46a82a511ad0b4e14c878709ea0e7a073c159017e0bbc17282d301ce27d40638a0909e603a2169c2ef02b202fc66940e782b21592064c119023600ac0138029012205540348003000a009406480e7118223ac035806d11c623bc61880bf05a60c2416b84ef067323cc06388e7030a30a2184c45709ea0f6c2e08ebe85af23c422b833305ae23d415288f2819713d406542d38e560b4c47c42d788ae0edc1e942d388ae1c9c39688fd11ee190c12485e28197157c8ef40c98232056408d80bf0056009c047815500d2000c002802501ce0324466806b026a01b44868945048a032c1a98c3107520ddc495819d818e25241de8181004505d60ac8128819709140ac89230fae032c1d487250e621ccc4a88c27129d032e1a6835b12a21ca40ba88128193009400280010006024404780270056046c08c80e702b2032405f8155011a01a40658353033a04d409b806d05ae13742d884ef09f613d4169824509460ea41bf837106ee1a9419f8309126625ac4a08997067225943d98dfa86130dfc1bb86a512de0914063835d127624dc3d9868f1bf50b4e03580bf00d20b4c2b342d780da04dc09a815505ae30c4184433f9262031c4b14309848a0d4c0ac83a906fe0dc41bb8309067e0bcc4b0892f09c6257219fc35302b209141d4837f06e20ddc184896f0946115c199833f06ba24cc4b3896b1282258c4b284e5132e0ce21aec0c712620a9449a433f86a605642af811102510c262f3915b0d023ef436086650cf60bcc346895f12c224fc4ab872907fd0b5e03580bf00d2159c17982d3922a031c1c38294833b0d4c0ac8155033a09143b088c905a616c427784fb0752235446d837f0d260c22169c76111920b5c46882f311aa0b4c46d8693067e232446a88db0d2609141a9815907520dfc18442d78ec22324122835d0e4a1cbc39887330e6a237c46e88db11b2)) (q (ReplayFast.packedGroup 6 0x295402a88ad06660b444c14055874a16d41d380ad001e02a2022c7330e5e2dac39a8b67047628642e78c3d008e328c169895500aa317402280db001e2f3202ac011003a2f340c58cc6808b1cbc3988b6d073607d41d28047008a07dc02a873316d61cd45b3823b1432173c13d8c7d063e2c1419d82d312aa13ac12a82dd03661c942d183a7072605344e5838506c21ad4182842b10e509ee02387330e5e2dac39a8b67047628642e78ca30b460e9c1c980f105f2331c0c58bcd0022003c13d42f98e661cbc5b5873516ce08ec50c85cf18fa168c1d38393003a006413dcc5d0292304409889ca80ab1ccc3978b6b0e6a2d9c11d8a190b9e33dc0238ca307420e6c61e828b00a908ee02381d9874a0e840d88013035101561398ab0808b011c0fa872f0e662dac3988b6d0e6a2d9c1d283a114aa18246a285cd0b9e2cc450c81b1008a22b4199898300c20b42023c1f50e5e1ccc5b5873116da1cd45b380471432173c02a8a550c1217046a2405582da015209cc3ad012f45142dd40558e661cbc5b5873516ce011c50c85cf0e622db455886690b8e17046a44047873e012c0af872f0e662dac3988b6d0e6a2d9c39280471662113c2e6805502d2295202ac23b0c120d140ec86550c221ec2023c39f0096057c397873116da1cd45b38055004a011445681550482114c04d87570e8a1ec40238ab102ce2954304834503b1011e3978055008e255402288ad0e662dac3988b6d0cd2025a02ac39f03ea1cbc3998b6b0e622db439a8b670b6a16c41d383a5074201543348ab102ce29543048bcf01de30fc4aa80db00c2317c00b80aa80ab0e7c025815f0e661cbc5b5873116da16c41d383a104f622b402a898300ca153c1a3816715620b6c09c80b106c904e60a8900480ab16d41d283a7015601a41cf804b02be07d4397873116da1cd45b387250b6216ac1d0839b00aa295411d8609068a2ee45e781d90f5e1ed43a787490f1222540778c3f02521bdc4aa80db01e2163c62f81390282272a13dc39f011a3b4439785b1074e0e845588365012f1ccc3978b6b05b61cc45b683410e6a2d9c1208155011a0e7c0af87250b560e9c1cd84eb012e02c44c1812900c2078c25987450f8e223c13d82f907121f4c3a3887709450be612a872f0e622db43928367139604040818b0516c20be42a086f486cf1cbc1d0839306d60d9c544811f0302032416244b38e661cbc5b582db0e4a21d4251c6b50b9613fa04bc7330e5e2dac27582db0e622db41a0873516ce114c1208155073e012c0af87250b460e9c1c982810f8e1d143ab876d0fa2025c06e838900d202fc09a814d13950e7e0af81f50e661cbc5b5873116da1cd45b385b10b560e9c1d283a107360e7c2e585cd0b9e2cc450c84b3115a13740aa84a303f2059c5588341025a260c29d81af01de255488f80b11882194461f453b85b60094023895509d602c4070828113221db227fc5b50b620e941d08043117d138e01081ae89471cbc3998b6b0e6a2d9c1cf85cd1662173c50c84b3115a07d43988b6d0b560e9c1cd8a550c122fc402784a289bb1cbc3998b6b0e6a2d9c1cf85cd1662173c50c84b3115a07d43988b6d0b560e9c1cd86691562059c52a8333094512ce2da83a7074a011405644a3825a260a246c7310e5e0a7c6b084638dce0c9405c439f8b820e7a1ffc29f023d0e7e5f7800718790e1e41a85ba867f16ec8bf83e683eb170c0fa87310e6a1cbc3998b6b16da2d9c2da85b10b560cfc3338b5f070e16f4249839f0d5e173459883d10777452c68c439f97de002465143878e620e1c39a816d0c450cfe1c381f50e621cd4311816d067d0e1e0fa87310e5e1ccc5b58b6d1562170c33485c5067f2fd40048ca883eb1cc439a86230e5e1ccc5b58b6703ea0cfc1c285bd0b8635242e685cf1662010c50c43858e661cbc5b5873116da0e841cd86650cd20a44558435d8f0222443b6433f8e661cbc5b5873116da0cfc334835d15610cfe39887350c4607d439783a5074216f40d88a190e621cd431185ff0e661cbc5b58b6d16ce1c9416e823f0b9e0e1402a89830a9e0d1c19f86f70b2e225432a874910b90e16399872f16d61cd45b385cf047e0b742ff87250b620e9c1d088ad08a6195442d874710ee1ad4275836581de255219cc3a106710d7639883a10e6a188c0fa833987360cd633282908667044c0e58609009e019c5f842f390be1faa099c3a5074246c208fc11f02660bc62d885ab0939047e2df86650e5e1cd4577873315e60ccc56685cd09ce0bcc3988af50b6a16ac6a286090c0e290c56784110096016402d88a912fa047c16e82db13f62aac0b3830882671cc43978af50e662bcc56d86670e6a2bbc1998acd0b9a0bcc2da85ab07420e6c19a8acf0822012c19c85bf1aa21824521805900b622a44be813305ba0b6c17889fa867316ac2da82f30e5e1cc457a873515de0ccc5668335159e1044025873315e617341d283a11a8a1824521805900b622a44be813305ba0b7c16d89fb12762aac0b3803f03610cd63038d1286670d7401285b10b6a0f4c397873515de1cc457a8333159e181c1ae802505e6168c1d383a507420e6c1c9801b003e0eec0a6902518be2b944df80c312750cce1ae80250b6a16c42d5833307b616fc24e43338e5e1cd4577833313f60d74012873115ea16c41d383a1066a) (q (ReplayFast.packedGroup 6 0x2ed406e87450e662ecc1a387c702be0a0455e816d0e621cbc39a8bb5068e03743a2888f0a9e1c9437b815100f6011c2f38054850319a416d8280809f03743a2804f0cca1cd4397823905e22e3a027c7350e5e03743a285b5111e1e043988bb5068e153c39285b10dee17fc17c804f0b820f6a16bc0311465013e3978735074e0e842d880ef12da02c455e85b5074a01ec05688b3169a09f416b8167009e29a217cc72f0e6a16d41d283a700f602b44598731176a153c0a885ab05f108e639787350b6a0e941d3807b015a22cc44787810e622ed41a3854f02a21ccc5d987250b56199c37b85ff04720be62b380510822015211cc7350e5e16c41d383a1016608e216bc72f0e6a16d41d283a700f602b445985b107422eec019823981de25b206ec72f0e6a054403d873317661c942da85b10b560e9c1d2876d10ea0b4c4b684eb05be037c06e8025016602b45c788b300662d341ed849d0cca172c35a41d785a625b209acc7d0d5e3212080c2d718850256399872f222102462da83a7074a0204055407b8e5e1cd4169896d0122025400d8017003201f403f8aa5170e192c03d8c5718963184890841d18b2071402c83f280f71cbc39a809105a625b404a807b13c201fc5c3857700fa2a941b5801b001e006432a85cb002e01a43998bb305be13ac0a9804b0e622ed439285ab074e0e841cd83930c560304346811f0d660b1443988750e9e1d143c48781027a03c409489890a9e03cc2b38b270162098455e40958e5e1ccc39a8bb305be13ac39285b50b460e9c1d283a1072602ac0088015002600f401d814d070a17a44f08c5d1822331c31580c1026a04c4346811f18fa1acc16288730e9e1f2c04a822719c607fc552409584aa1cc43978735176a06cc18f8b2706760c12048c72f0e6a0b4c4b685b10b560e841cd8091012a0be40eb81a50b7e04020ebc7350e5e0be400983a50726003c4598025012a010c5a68451074206a40eb8227154a00542f0859683af057c397873505a625b40a9804b0e622ed40d981e314d20d1411c81d701361ec444887568bc31cd439785b5011e192a17cc0950e5e1cd445982d312da0be42f08b4d0066187433d839f0d831cd439783a5074217043e486468cf72ef45e587350e5e16d42d1844317a2109c5c3461d874a0e8400c823d0265178604a82f909ff16c42da83d288971cd439783a5072606041a0c645045d0be61d283a1004206bc11ec5c1034d0256397873511660b4c4b68153009628cc018823d05f209f40ca87470eb2026c04a844b00d22e1c1dc861c832b08f4018872f0e661cd45d982df09d6054c39285b50b621dbc3d0887701be02fc1a083d90b96065435981710d1a18aa1a0c7350e5e168c1d383930772006c5c38bbd029a01b44f042f985a6024400a80490e5e1cd4169896d0b6a16c42d583a107360f442df85c102030a4424e8abd016e2e3a048c72f0e6a22cc3998bb305a625b416f84eb02a61c942da85b1012204042258451170e2d341dc8341146600c40708bbf0ee60044009874b183a21f431582f907a10d062f084fe81231cbc399873517660b4c4b682df09d6054c39283a507420e4c119823d04722a945198a69030202440708bbf0ee6003c00880150e96089c60e887d03c618ac0d482f98d1a172c35941018e5e1cd4459873317660b4c4b682df09d6012c3988bb50b6216ac1d283a10cf600940188a330682069c08086650cce12745c741018b8e310a048c02507420e943978735006228cc1a081a702be00cc5a684ff0b961ccc5d982df09d61cc45da87250202024455e866905f20a021a0c7350e5e168c1d38393003200740c08bf9029a2a9403589e082031cc43978735176a16ac1d383a107360d1c1a0833b13122af459381290122040400c818113c22fe40358aa48cf7054c070809b0ede21e43ac46558b6a16c41d283a1035e0f6413e462b8e6a1cbc2d885a307420e4c26c82cd173a031408f461d8e5e1cd42da83a5074e02ac45985b108a20f4c5a64611874e0e842d880ea8bcf1c942da85ab0f02223c2b386f7009617962ff84108bc734642558d0c8b2f336468a8201197d089639a872f044a191a2c7cd211a5e10746a3457585861a8a2b3c34702410d0e3348342873f2f2468383c51a1d0e1639a872f070a17341cf43858e6a1cbc1c28b4c8acb16d41d383a500fe02a22a5c7490eb5151e3a688208a871cd4398872f13ca181c4f0453b8d3a1ef426ec88310d1133e1809178896711b4315825a88571ccc397842a89470a8408f442b899e1a821b0cd231a7612ac6a940478e6a1cc4397804706c22ed21d6c0ad11650e7e2e98a32870b173c509436789a61a821b2c7330e621cbc5db869317450d863058a6a86670b3413340478e6a1cbc0234299874a0e841cd839300260074812427d8e6a1ccc2f4872f176625b45198b4d0ba600dc5e6427b9a02463466740478c0e18345344045808a16fc02341f586560722023c29904aa011c0fa872f0e6a2d9c3988b6d04f6182452a839b074a07dc02285cb0e662dac39285ab074e0e84169829112aa2ac413484eb05be0c7c13e81290162260a13ec669068209f417cc6b50f8e224443a42998e5e1cc45b680470e662dac1d0839b051a0a64558427b83ea011c11dcca5001630fa02ac04703ea1cd43978b670e622db41cd83a503f6) (ReplayFast.packedGroup 6 0x113c39a87250b6a0e9401e85e9116a00fc120897101be194c3128443045e031206fc7310e5e1ccc5db82df09ce011c2e6844f0e4a16c42d1885d10c2217c418887b0ee21fb435980df0792026634684b503ad010e02387310e5e1ccc5db804116a617341d385b50b62168c1d283a1072602ac45a80990042007c076814d12e227940198bbd179a01ac021822f1551026604c872f0e6216d41d283a7015622d402087350e66168c1c985e90086110c0628181045d0316398872f1716011c554863105310266397873100820e7c5a940438e6a1ccc36085e8808302641dc84ff013209f431283b9008e1cbc3988281116a114c12081550e662edc39283a70b62168c1c980250022010c020814d147225c44f285cf05ba13ac329885d10be21ec3b886b301be1a3411c40998e5e1cc414088b50e6a0e941c98b8b018a026400e834105331cc43978b8b0e6a2aa4325806f18290266398872f171602640628281116a1cd41d385b10b460e841c980ed029a25c44f2806d177a3054018864b089628e204cc0c5008e11243978731050222d412081550e662edc39283a70b460e4c01280110086053451c89e50b9e01b4329809910c220c43ae4281874e16d41d29174818b1cc439780470e6616c42d183a5072618943188aa9045e0a640c2801d004225c457a86a3018909f62da85a30772110a01ec7350e660e9c2da83a5015600f401d85e88473030c0ebc4d917450696399872f0d41031626c80c4832b14a41fa41678b7e1cc43978733176e011c2da85b11a1e17342e78b531472010c1ed40c58e621cbc1b280c51745050668087bf1a8103160628c64823b050411740938126261c4c080f912e9024e04989c701ea2c8208acc810ca231f2089c7310e5e1b9a080c43507ed02c6058810106020c0c66a410199da0bf468140f781f2321a06ec74d0f1d02c66368c8705fe31ba03dc5c700f5024e07b80f313b501ee1d2839b0b8607ea02ac7350e5e1912027ccc71a960a7c67b40478e6a1cbc2d583a7073601ec023812d1311011e03d872f0e6a16d41d383a507420e6c1c98047017e01540569025116625b4027804500a22eec06d8bde809f16d403d804f0b56103a02ac72f0e6a009402a8b8f020225b43988bb50a9e0d1c0498733176613ac16f80af02a2044a049c047017e1cd439785b10b460e9c1d0839301e205244f080f501ba2ea202ac04f008e02fc398872f0e6a2ed41a3854f0e662ecc39285b10b56168c1d383a10726199c272809301e205244f080f5175214d429886c508d21bd44498747102a122c059805481271cbc399873517661cc45da8047017e0d1c2a785b1074e0e8408a404f808e02fc398872f0e6a2ed41a3854f0e662ecc2d883a70742013c07880b1004a024c5c7811580aa13940a882df0166044e070835d0239024e02787350e5e024c5d485290b6216ac24a40b1809e1cd43978093175214a42d885ab016212545c740b18e5e1ccc39a8bb3074a0e4c1cd83a1008e02fc812896d05be13ac2da83a700f602b44598731176a054439285b10cce02cc11c87450eda21d407086b50066172c1ed8b4c812714042d18047017e0e4c1d3804f0226042c0a6808507ed014e398872f0dc9013e02380bf00f61cd4398872f0b460e9c1c9814913c2013c5d480f50ade2f8c080896d0182047c02980b1157a024c3728c8681271cc43978735176a0e6c1c986c50da22c9c130832a80a71cbc399873517660b7c2758731176a0d1c2a7815100f61c942da83a7074a04743c087450eda20a4070859b004a024c1d6404f808e02fc39787350b620e9c1d080550e5e1cd40278053171e02cc60f4101808e02fc30840dd80a60156075896c80a71cbc39a83930b46011c05f83a7029227843988bb50e662ecc39285b10b5613ac16f80c3173a11cc26a85330d1a1b1402986650925014e1a3854f0dea0cf4358404f8e5e1cd41c985a3008e02fc1d3814913c204c403d83a507420e6c029804f008a0fcc2b288b300a22f640078019204a2eec0d382d712d9014e023813100f6014c5ec811517f1014e05f83a507420e6c1c9800f0036006481285c10ca9013e39787350726168c02380bf074e05244f0813100f616d41d283a10736013c449874700a6003c00c80ad204a069c459896d1466065413e405380f62f640048bfe809f01ec2da85ab0bca1cc4397873500a5011e398872f0e6a2ed41a3854f0e662ecc39283a1073603743a2888f009e011c2ff83430dee0cd455e4047808e01ec2da85ab0821014e5da83470a9e1ccc5d9872506861bdc19c8abc808f013c03d87350e5e0e941cd804500aa07ec534804700a62fc202ac04f01ba1d1444787310e5e1cd45da854f0e662ecc39283a1073617fc2e1834305222af2027c5c500f616d42d5841100aa013c022810100f60e941d0839b07261eda080c7350e5e014401e88b280ab03743a2888f0e621cbc39a8bb5068e153c03d873317661c942da85ab00aa2e3c33386f70bfe104402280471a2e1a2c0b3810080ab1cbc39a8055020205ac55e80b103ad040602787350e5e1ccc5d983850bd2004462e4055809e057c06e87450f8e1cc43978735176a0d1c3998bb305022af402a866505b60694399872f0b6216ac1d0839b183a0a3c24b8101099a0af435242db8e6a1ccc1c285e91879015639787350e62))))) (q (q (q (ReplayFast.packedGroup 6 0x1436286870b103e20c444d48778be61bc43d386dd100a20e243ac6b50b7521ce2f685ba90d31d840e448618c5e18b41eb41d78e6a1cbc0eb485d8e621cbc5bb8b790d922dc242dc7310e5e2d1459e86c91685212e8da817c875b1cc439783ad06822c643648b168f071e0c1da48478f021f8241ac86b109920be2838b70904f0a9c2578adc90430a44133481b9a7a280464047ed8e6a1cbc6ac8d351a82107428287ec902b20540ce8d36902f33145008c6a902b35846a18c871a6e141c8d648138be61c1c3f548078e0e1b7a3ffcc87188e46845fb47fd802e13623fbcc7d1a5e1fbe2fc850b07d51fb689b8a8c875b1cc439783ad16291fae36f87dda27a22123edc2f522f11f5e6788d2b099e31d23e9cd1f1a561f2c63a47d18be616ea3e7c5f3228d1f2e284867a8f9317ac1b247c78e6a1ccc5a38ba50ba628a2396c7350e661cb23dad1bf0f891ece1808c7c8f630e4c1d082c70e62356c6658d5919fa34f414f84ab023e2b8c36587af8d921efa3d0c39307420b1c13d811f0e62356c6658cfd0ea62b8c36591928f1f0e4c1d082c704f6047c3988d611ab2333c6808d35083a1d943658ad68f13005c13d478787260e841638d251a5634a466083ff19e11e0e3f085f30e0e1e06435884d0c791d5e6b08ccf1a021d5c642477f9ab6332c6ac8cfd19021dce14f87578602464a3a9cd59096a31823a5c74b0eae34a23a5c7530e951b3e36786a48ecb1cd43b2477197122a443b7c62f1705119e39a872f08ce2a2a3b2d1930ec72b4c08f476183fa05123afc1fd23251d76399872f008e2e842e68b448eb72b443488b748eb31cd43998b990d222b7a3abcd1f095e315a3a9c4ab096a316a27fc73509fd18ae20981fd0c9509ee3158c4b04f60a8465b474f99ee34846a5804f233a34e23a6c3850e6a1ccc1a286cb13fa2c8c2e98afa868b1cd4399873106891d2e6a084ad18c91d268e683b489ff28943d68b3e870b1ccc3978047070a13fc2e88b508e8f1b7c40384708e8b349c2e38c9a8e77220c40484708e73173c2e88a808e5b2a844f685d314fd1bde294847c8deb0e4c1d082c7182a300460c8c0507ff1c1c1ff4495892a352a36ac4ad08e11b4616b87350e5e2c2c3178b108d9f0a4c8bc46c1893e451a35ac6cf0daa00ca358c4ab0cf7455c23846118e6a1ccc3088aeb1592173c5654655904a18c640784708c5709ec14f82a7189d1876663804f232633da308c7350e6627dc4fc85cd13e9179e1d283a10bcb00440d745779816306439a87330b62168c5fd84d9054e12d45708adf0b9e1734061456793e205ea2b2cd351a3a1cbc2d885a3002e316426c84b51535153e53c86cb1545151e36586c9238d143e50e8a1f0b9a281227fc7330e5e0e1451b44eb853a45e2272c7070c79128e69585b10b46136463384b505422b4209bc7330e5e04da24bc7350e662a4454785cd14f912566a38c5d19ee122e38384a288e7168c2d884d90e6a1cbc6ad8d611a56067463384b508cf2de43178b72826f04dc23386910d1e29c2233c72f0e6604dc08f86931535113e3f9863d0893220c42543d7a38205f21eac5cd144d0f2614f8cf4875b2e543658b9686cb20fc2dd435d802e0b321a3c49f07690d165d88a310ba62d2a1a1ccc91aa60a7c67d43418dae1b44019433d866a2e043658b7e86730c0c8a043358e621cbc5848b110d922c3a182c6f10d5e2ca217cc62d114a01b44d942f1947a18b451d4051948a25e402888a285bf07fc3c242db97e6074c6a742d78c6e18c402342d39902142c6ad42d199020c0c6ad4299808e18c454f42818e6a1cbc4e789cd0c5e26ba13ec5cd16f909e628585f922b909062dd9145076108e602287350e622d5c3168a4f0c122d6a0ebca7d167618bc59a4167849a02a20a1c57f0e4504de539916f153104b6088847d0b0e053208cc46704a602aa076c3d50b5e0f5a06fc45504f1031622e85550b7102ce343855d0dfd015e0ac812c808707040a1403f8276143c01cc5470f1d00ce0628039001e1cc439781670b6216ac24e8b91074e0e840778971006626340598c308067059c39787310b6216ac24e8b910e662edc06f866b157e00fc01c804b0b6a006c1e98b5302da00cc53588b500ae010a06fc72f0e620e9c1d085b101de25c40b3803917a6310c06d801718c50316398872f05a226340b387310e5e16c42d5849d172230c405982d312e1030e08c817a816f08640e4403f82ce1cc439783a70b6216ac1d0839b052203bc01f849d157e25c462180b71721026660b8c110d5e3062019c72f0e620e9c1d085b101de25c43998bb7008e13ac229824102aa1734019809b07961d7c3ed87ee80871cbc3988b6d008e1cd40e5860b0c46344a020c5b50b620f4201fc1670e621cbc3998bb70b6216ac1d0839b0522127455f866b172100e60b387310e5e1ccc5db80470e4a0e9c2da85b10b460e4c0208b53089e17342738043004a0054008814d13ca03146a48c111a42317409b80c312e200e401f88b51472090403682dd1716110c312865310ba217c43d80990d65030e0a787310e5e1ccc5db84e7008e173422781670e4a16c42d585a305be030c5d184d90d1a1acc43b887d10f220c441587730b360384243849d17210316398872f0b460e4c1d38043002205344f2814f0026005401280470e662edc0208b530b9a) (ReplayFast.packedGroup 6 0x243408f868f158a26f4578897b0d9603cc643490d854a1ccc397829f0d2a1a4c637898b165603cc4f1461d8c3a34621a1c72f0e6a191c0fe911f0fbe1f944418825106e1e742dd81790bda06341a185c5195918762da872f0e6a191c88f81fd047a02e430e82a5038e0e4c1d082c70b6212a424f890f02d22432487c5b50b620e941d081a9121b0f44474461d9a9a187467b44a98e5e1cd432381fd0c8a104c88f83d7076a0a7c02787df0fca340c4418825106e1e742dd81790bda06341a185c5192108f639787350c8a191c11081fd0826447c399823d0d461a8414982bd093e24346008cc1189631ac1da8131095124361eb8c0b18ea315c0988755854605f22bbc8250ea908f611e8577223e23ae2e087448fff1cd439985b50b620e941d081a707a617a23a2c3a507421b4c00881a6847b447c65f85b10b561ffc344872f0e6a191c11085b50c8a168c21e823d0aee24341fa8501118e09a44758d210e8a34aa475c72f0e6a191c0fe8267052605f43ce88250fca19142bb8413076200441cf47ff8e5e1cd432382210b6a19142d1843d047a15dc48683f50a02231c2098479093e1ffc683474583fa1cd439882f50382188c69185ed0b7620dc41c888310d61e5c44281790dba063437887448fff07f439a873107ae0ed414987df0fca09ac441882505ea07043ba88370f3a188c0bc83a70b6a16ac1d2839b002204a4055805d0ffe23ac2dd81910bda2f3a486c5a301be11f423d890d01ae099a486c5b10b561a26344849c8aef1cbc39a86450b46191c110823d118e447c39885b107420e6c1c984d9059a11f423c826704d6140406f868905ea0704311857710e717041484817896a0ed22cac83710e515de34483a7005215dc02088e3102e35846428c651aba354c0988594902f168c2d884d911fe205a471c3a5074205ac0d448178e6234846a68c7d18ba35246a28131096a1bc44ea457787420e4c1668c010aee304211ec7330e5e16c42d1823d07b344d4351423d8e5e1cd432286470442231c1d3802903fa104c88f83a50742244447183d90da6004411e46d38e6a1ccc2da85b10bd2179600883d287b3447c39787350c8a104c32381fd074e088401488c71222238c2d185ab0a6617946a08d61190a14240088d4b199e16d42d883a5074206bc1ec8bd50322235a2f2c1fd11c616c42d184d1121e179440b8cc08bcb0a4c2d185ab0a6607f41d283a102fa22d43ce879f104a1f343f2880f107e243445e85e50e661cc402085bb070a1b1c369868f1755243e2da85b1074a0e8400881af07b222d4474c8e90709238e2d885a309a216ac299874b121e35046b08c65190a04c4471491198162ff46078c1b14023062463c7310e5e231a487c74b07420e4c16685b10b46134c48788c1102f205c668490f98ea315c45f8131137523061eb88c1117524361da8d1f1a5631d4485c50908e124261c983a1058e1ccc2d885a304f6136408f8ac10d1e2b12483cccf04123562457c9cf00d622ba482c7330e5e24148b6811e920b1a3c34a8ad49207109c68a47b39a4a1944691461d8f66187247bc8f707ad2406357869a8a1f1cd428789010ba6173c59a49018e6a1ccc5c185d1166d23fe1c285b10b460e841c984d9059a23a647483d48d4b127c14986a491fb14a41fb48fb94de1ccc3978a950d222a4247cc5f507d523de3478ad491eb16d42d588f38b8a078c20848f18e621cbc477c5270dc923b61da869b0fc621b6428886c910f214444348eb90e63512474c6950c21239e39a873313d62a442e78a8e91cb14b405c48e38a12274a453c8a700da26da43ec74d070a18b443e489f8e6a1ccc398872f160e2dcc5bc8b7516ee286c2e786cb1a991d6e3ad8b7889ff13fc6ac406f80de01c444f47af8e661cc43978b7916ea2ddc2338d5919fa34f46ad86910f5d23863178d5891bf119c46a8d5a8e5b1ccc396450f8e6a1ccc28748dd80d20e4c1d2822f0b4616d422185b109a21e1c3d8842708cd22b64568cea91b714b4372487d8e9a1ccc398887d0d9627fc2e78b0c917b34ac45e8d6091a32344667448d891a340a46ccd211a9612ac69c48d78e66235a464c19100222f4245bc8c9116e349239cd12f23951cb6396873913de17344f448d78f8e28ac2e68a0a91ab1cc439785ab0b462de45bb885d0d9614cc18f8b0691a706444f448d1998212ac66248ad99c212ac66d43d58e660f5445648cf876a23368a187a491971bc401948c98842109c68e48c786421b9a461c6f11a4d23061538c5b1402312245fccc1054e315a45ec4ab1a8522ee66882a718cd22e62d185b500d2110c6ad8d251a6613fc20f885c89ff34942558d3c87ab1ccc27f87ad07a922de20f8d32916b34846a68c7d140234e2459c5f522d122b627f8b410b9e282244ac707199633f469e8d33053e2252454c707023e0e1466382a718b90d6e454835b18f522a6284850518ed2296399872f008e2eb42e78a2c914717445a448279a7a356466585b10b460e841c982cd09aa209c63046f58dea306a44bc7330e5e1c1c3498bac912b047c39987310a0a2ba457386cb0d1e1efa449c7350e62011c5d386cb1635223e2f59188911b1404238487d9442174459c48319a4e21dc691427d870a31d46958d250e6616d42d585a30a6a10ec68e850b0f8e18b413e8b32903f0ed431d88350fc1)) (q (ReplayFast.packedGroup 6 0xa40b888b7002e1bd219ec029114605c41d0839b07260cf4135826905260b3447188a50f66071c280816d10ea170c14848a58b6a00a42d1843b0d8a05c42d58535066a22dc2c7804111920b4a451c5f30bf234ca24ac39307420b1c2da85a308761b1439a87330b6209ec26c878f092a047c38380410ea62b1c56f85cd15c10f26014877307910cf62da80290b4610ec36281710b560c7c29a833d08fa010424f87f7116e163c169841d1a6a3034383813307090b4e2d585a30a6a1ccc69982d3182a04cc46b87c70b9e228a3fbc171076a1f7c3f28883104a1fcc3ce87f70a1e0624471817b0526099a19ec02902e2244c2d586c50b4614d41ad833d116e163c363841d1a6a3034383813311491b1e014801718290cf62d885a309a216d4014843b0d8a1cc439788d517022dfc27f88d90d8e0cf2489c5ab0d8a168c29a85b109b211f42d185b109b216ac36285350b6a10ec39a872f06b61d2c413885d172e18b45c9490d8172239e1928112823b0e941c98111023a072219ec7350e661cbc5c08b7d16f6173c31791d6866b0cd41a0833c91b71b0435048c9870a18b43a648958de2352219ec7310e5e0cf243ac5b50052168c21d87350e6221d444a8d4b1a6a354c20e8651008e2c2c3658b84912b16d42d1843b02e21c1c0198047112a34bc2dd858f1a8a20f430388250ff20f8a44ac0470e661cbc1d283a10ca234c420e8b890d5e173c6a88a230b8e06a243acd470b7620dc4418797119205ea425c1710b7620dc44187970f1205f23e9ccfd053e35623d9c3a107260c7c135811101a20b323d7cd251a52348469587b30e0e011a3b9c17107260e940fe822f002e1d960b8827b02fa1e7441287e507260e8416385b10b461344399874b15c21cd456f811f0ee60ecc316919a8e9f020c0884745802e1d2a1e4c17100520a9419285b10b4613443c387b107260e8416382f507921d141fb85010e9e1ebc16b8427026e1bd4680801704f61d923d7c1710f0e16c42d184d10f621d141d083a50f5e1d2c00b86f5002208240d788e68e8b05c41c983a1058e16c42d184d10e6a16d4209808f002e09ec3a587730e77047c3178ade879305c42d885a309a21e1c3d8839307420b1c2da843b047a340c6b0829f0ec908f62d585a30a5e05c43d8839307420b1c3f68895026e047c16b83c90f5d013e2f685f31a9d00a688f872f0e6a191c11085b50c8a168c21e8029009e04b411e874511d61aa2096c3a707264654294831f04d60af4096423d8e7608f23dac7310e5e236a11ed11f19821cbc39a8cc50e8a32dc014804f0d52191420987330f6a1a8c350849f01aa0ed411e81108f6b1ccc39782f50d461a84149849f0f6a097a3c8d1430f791cee014911f009e1d1435485b50e5e1cd432285a30c8e088421e81fd0e661e4c39d8d211a5633c43c881790f3e1f3441f86a30b760a4c35a91928f2306440088bca8e8b013c01487330e5e16c42d1831f226a09aa39dc72f0e6a19143238913009d1aa6399872f0b62168c1d08393058a134c35446f78b62168c2e086f6809f447c0278cbe8687333c66087310e5e16c42d184d1198a23441da87df11061ef4404847108da14041a1825d05ea0d043748cd0868711fc399873104da1a2c66686af0cda2e7a11ec7df0a021cea027c0290b6a1cbc39a86450b46191c110843d03fa104c88f823d0f26013c1a184a98b62168c2e084a90a521bde23e874509b112a62e087ff00221dca027c5b50e5e1cd432285a30c8e088421e80290f2608f40fe804f068734a46958cf1053e05f43cf87970f9a220c41f87bd10ea462a027c5b50e5e1cd432285a30c8e088421e80290f2608f4027849f0dee1cbc39a8647044208f42da86450b4610f40148793009e07f4209911f0ee61f4c42588d9117a1ad404b8790809f1cbc39a864703fa1914209911f07ae0ed4254804f06861232425c5b50e5e1cd432285a30c8e088421e80290f2608f40fe8413223e1dcc3e98d011a961e446b0834323251f4e2da872f0e6a19142d18647044210f40148793047a178c25447938e621cbc19288e50dd11e461d883c500222f521e4c4ab07911dce13d874b07ad08f6014831f047a1a961d0839b0b8216fc1488268847b16d439787350c8a168c3238221087a00a418f81c7118e07f4209911f03960e841c9826b04d20a4c166826d11c605b411e8d2102cb326c0c6817d0f22059211ec26902da09b4135829307ae05f4425849f0f2e220c3c986f70782072c46c88bd078a1d342e8801102ca2f02014d11f047a00a430ec7330e5e0e841c986a30d42035c1624029a23e32fc11e872f0e6a191c0fe802901721dca014d11f0e5e1cd43228647044202e41c9823d07420b1c1d3802903fa104c2d5839b0c3a0f5c3ab81291219187688f861d0b821ffc11e801104f5187611e872f223e1ccc398861d232a1a9465b8cc50fa61a8c35086e50dce0a4c24f850111270bd43df47d3a32a32dc6628c6b198e1ccc2d585a307360e4c1958cd10a660c042848893163a17340208af88d4b08f488f861d232a1ccc39785ab0b4602e41528533122e34ac36687d30d4a1f5a48bc72f0e6a191c30e8645122707f420989118e661cbc35186a1121f0a4c24f83d68c3b447c65f823d0e5e1cd432381fd017218743b9cd291a5633c43b98c74921b0a9405c87330e62) (q (ReplayFast.packedGroup 6 0xcf409980290b6a16c42d188c71ac2356c6a68cd10032110c60d842700821ad424b4473867a04cc01487310e5e16d42d885a308761f443a384730fae00643b288130dca1b9c28082f5102a1ad431a82930082125c67b87f71a5d125e31a87350e66143c3d9817f08ce125c347876e902734dc2fa915307d61404360847c8faf1d1c099833d0fa216d401485a308761cc439780190eca1f5c409882f864a1b9a40acd350bea45aa409c33d0b6a00a42d1843b02661f443a380190eca1f5c39787310b5614c437247f78bea45e23ebc5b10b46134439a87331ac2353445e863516ea119c5b985cf02fe286a366c5b50b4610ec69b819d0fed11ce099833d0fa216d401485a3087616c44638d611a6e1f5c0ce86cd04d60ae426c8c6708e612d4545817f113d1f5e19e88c71ac21d1c09987d10b6a00a42d1843b0b6213443eb8765117a237c3fb863502fe0c7c44f47f78b4616ac29885b109a234dc6a188bd105e321a3ebc5b10b4613442da8029087608641f08d37117a067446f474782660cf43e885b50052168c21d87330e621cbc1d0839b1a8e356c6ac8d33118e33f437285010032305445b91a51a9e17142e18ca71aae0a3435787468fa300a4398872f1996330c66885f5083a1d6e372850122d518d648287330e5e1d6a19ec35d067a00a42da85b10b46006422186b50082007431a87d1084e302231acd4b18ba1c1c25a86348fa31eb43d9c7330e5e011c5c485cd16750cf609985b50b620e941d08cc7199e1c1c0238651067a33223d7c50108f91e7e0f581c68ee7306425a8bfa8ecb22dc20e8c0c8ec71cc43978b77160e1b2c5bc474784ea2ad2366c5b10b56168c18f853508fa1ad600e84d88c6b1cbc5bc8427182201043ae45658b62168c26880290b6a0bd400c844307ee14042b287071a82306421391aa8acb17cc3978b79084e1d1c607448da29a0faa231c5b50052168c21d885d116e0b5c20e8c0d1a6a08643838564875b16ac2d186c50a5e16c426888d11986107442e43858b62168c26880290b6a10ec0d48333803a1d2a169c31f04d506a62d585a30d8a14bc397885d075a107418f8d3506b61c1c5cb4165863e14ca099c7310e5e059409984631a5504ce0b281a9121a1ccc39786a10d460a4c24f80291ab61ebc441883702e235341698911084e306c0208133070a18cc2dd42d382ca06a448687330e5e1a843518293093e00a46ad8d4d05ae08241da8c1b0fca20943ce817b0322003c5eb41a982ca05c401483a107260b4c1638333023635846ad848d023e0f240d4849f0f5e220c41b85bb0c6618d41eb41a982ca046c6a68171074a0e8423e852900820a9447481c702d206a21e4c11f1ab61cd439985b50b4610ec69b8ad3033a23da199c3c906661e4c05c433380520b4c19986b502e2059400b85e68d6b16c42d184d102e20e4c1d082c70e6a09ec3a5873b0ec90f2619985a302e20b4c0b280290b6a10ec1e4858f0ee6005c2f38631864a07222f3c8bd11ba1bd22c7c0b910290f260b8839307420b1c39a827b0ec61d92199c2d302ca00a4398872f1ab60f2437342d382ca05c401485b10b46231c6b08d5b1a9a0b4c2f3849f09b201041c2858f07661f7c44188370666035c30843338d220ccc2dd458f878a163a2f3c17102ca231c6b082d31a9a00a46ad804111fe0f541c286950d1e0ccc2dd883711061e5c0bd81910b1f00445eb43338e6a1ccc1d283a107360e4c2f586271aaa28bc2e2818d195d0b4e1d0839311c6179c199427d8b7620f48bc8825068218c20b2c7330e5e05942c786a305263484014827d0f3e1f3441f87d11a4909f60148d2502f631540c88c0b001e2f2a0b2c7330e5e1ad413e816502e200a41d2839305a607240fe822f0f66212c36285f30d9a14a43bf47b380521dca169c27d02ca0a941e4852905a51ebe3ef8797076a0b5c0be427d8e661cbc13e86b58d461a8424f829306ba12562f986b5092a0ed235ac5f3012d0d760148d1484fb09f417a86b504d607242dd829303fa44e441b427d84fa0b4c280802906ba1ebc6a388131a951ebe0b885e7005201041c28d150f5b1c1c68c435d82e200a41d08393059a099c02088e306ba351c4548d4a86bb23fc68c42d382ca00a42da85b10b460fdc23e87fd088509f60b88029074a0e841c9827d063e0724135835d045d09f62d885a309a2059436280290b6a16ac29983f70826110c02082d30e8a0ed442d87e7238609f2169c8b51a9509f60b883a507421eb41ea8179035207f40b481c482cb1b140b880290e661cbc2d585a311460b4c68e858f0d461a84149849f02ca46543548cf10a5e347c3eb8505112604720b2c7330e5e0b4c2c786a30526348413e826904da071c0e481cb02da07f40b2427d85a600a46928d1d1a421b140b883a507420bd418f8c750a16010413e81a90b8e1714418458f9a4200a469286c502e216d42d883a5074234a43d78707067b17140d483d107090b4e19e82d30e661cbc35086a302e2465406b86a885a71ccc397833d0d460a4c01488a305a60c7c43442d38e661cbc19e86a10b461a8c24f82930052228c2da843b0d8a05c402087f7116e163c169849585ae051219ec02911460cf42dd883711061f7c0b8839307420b1c2da85a308761b141d284950f660ed41d889050782005c6ac8d4b045e1bd410484968f67) (ReplayFast.packedGroup 6 0x9ec08f8adf033a14044728ccb199e331431691ac833b231c398872f0dd20bd419280b9199632dc313917882ef047436280290e621cbc3e8882f0b1d047609980290e6a1cc42da85a307420e6c08e8d251a5605dc1a18cf10b82326c0ce84430b7e16f4693828d1a4609d43788033157618b455b419d803204740bb83431a5600a469285f30266330435485bb106e220c3cb819d181608240bc81890da506762398177823a34ac0148d2502661cbc1d385b50b62168c1c98d2909a21c1c019804702ee067400c844318160fcc2de8d23003a18243a5814d14ca2de44eb86d900da22c20cec177023a34ac0148d251a521c1c68f872f0b6a16ac2d1843b1a3a14bc13f850518162e0410c829882ef047401485b50b56168c1d283930f0e05dc11e8443045e067211ec029023a34ac6928d290e0e005c69483a107260b3445f811e82ef047466080291a56349469487070b62168c2688d1f0be61cbc2da85ab087634742978505172e2e0444b874b05ae08f40c48176847b1b4c099411d8e660474397823d0aea168c08e87330e5e16c41b3423d823a0d0c30e41a9834a050624f867a823b00a42da85a307420e4c0a08443023a08f40d4801d05920d6c6ad8d031ac2306c21384a286b700a409985a30b6a110c2de83f70a020d6c2d884d107420e4c164874b0aca1d8c2138c051832122c5fd435b809e34f427f867a8353168c2da8029088616c426881a90eca0d6c6b088bd0c6a0614233435b805206a42d585a30a5e16c4268833308c508f6099811d0b82168c2da80290282110c1d385ab074a0e6c1c9823d07e60fdc299831f038e16f40fd805b021200740a6423d8b4616d401484430b6213441d385ab072614bc0d483850eca35843668635063e0ae40a68110835316ac2d1852f0b6213446ac88b9182904762d185b50052050422185b109a204cc1d2839b072608bc08e87b10bce1bd446e84270392234417a832b041212a411e411d828200a41c983a5045e168c2da84430b5604740cec3f702ca072208ec14100520e4c1d2822f0b4616d422185b109a204746ad88bd0eca119a08ec5ab0b4614bc0a0802907260e9411785b5088616c4268811d0fda22e43194141803216c42d184d100521cd41d08393033a1ec4163814119a2340c6b088bd053e047c4308ade8283067401485b10b4613443d8801707260e8416385b10b461344398827b0e96047c57187070d961b240a0419d833a168c09985ab06b60fdc0d4853286b716c42d184d108260d6c1e483ad117a005c6688d610e6a0e841c982cd11761cec46043c9863e021c0e443ad86b6005c2f9874b228d0d6e09980291ab6356440d81a9863e1a920cec0190b56168c29785b5005210ec2d884d107420e4c0ce87b1058e06a419accd11a06358414f83c883530e4c1d082c7075a06a420e8d3507fe33ca0d4c5b10b4613443a2885c833b16ac2d1852f0b6a00a421d80690b621344319811d117a34dc366819d063e1d3c46f411d8b56168c29785b5005210ec2d884d1075a06a42f9874b0b7620dc44187970d6a047419a835b05ae10740be88971a691ad641c886b110a20f441287f90be60bd418f835b0dbe1c1c88a8d348c6716ac2d1852f0052356c69e8d330a0a1b1c41343d987b21a8a05dc25d01fa02ec61946298c6618a4023433d9a4a1cc43978d1d116e17d431a85bb052620f48bc882505ea1fe4374850107d504ce0998d0684ff34ac68f872f0b56168c68e852f116e14145c041338d6a0cf4399872f0d42133424f86a3052600a43988133118e044c372919505ea0c942808527003209fc3b283b50fbe220c3de87f304be23e4679427f98c2320460a88b702620ed407f87df11061dd2099c33d0d6a1ccc39786a1093e04cc8ca835d003209fc6a68c110ebb17cc213914684ff168c2da80290d6a0cf409991950032110c1ae87330e5e1a8424f86a307360e4c13f88fd065601040e4817f10fa1dbc287427f80521d941da87df110620dc3e7827f1a6d04ce35a833d0e661cbc35084cd026600a41d385b50b460e941c9809519963344625875d088608bc600814d084e0a040988c6b0f670c7c0e4475d867a1ccc39786a1026600a466585f3198e127c2dd883711061f7c1d983c5001e2f0a35ac33d02661ccc398872f0b62168c1a186b502261b9435186a105ea1404149849f09a60b0c65b87bf19891ad619e87330e5e16c42d186b50eba1eca3ebc765228d1ece0d2833c8ebb15d426946cf8a0a46aa35ac5a30b6a00a435a8443067a0d0c09983a50726332c6688cb7198a08bc60085f3084e072417a86cf093e46ac280850507ee330a367c7330e5e1b3a35ac0190d691d1e25691468d6b0cf4239c343002e1aa213ec7330e5e1a8c149827c87b30b0c1b343438e661cbc2d885a307b10cf6398872f08e60d0c477833d1a350d0e23980290d6a0fdc280875d0f660d0c6a58d391822125e21391ac868700a423986b507ee14043ae87b30b62168c2688343084e303c60c84ab0e8d0d0e01484730d6a0fdc280875d06861ecc2d185b109a2346402084968f67356469e8c15120646b23b7c42718351d7600c834388e61ad41fb85010b62168c26881330052332c66388d1198a0d0c3a3c471101a214441d80410b7618cc3ae46b58052168c2da8443082600641a1c6b50266331c1a18cb68d6b)))) (q (q (ReplayFast.packedGroup 6 0x166e42f88008b1f21e440c400d912200322bac891103915b642888648ad721443bc456590d621222a8c8831085118e43f84628a8321fc431450d90fe2102254c83d0b75128e419859a891720b42cd44739056166a233c8290b35118e4118550801b1d0c006444b8e5215b436485410a1904ee0a7813a827b053c09e413f829e04fa08dc5f30235037e2be80de82871cbc0a140b38e6202ca0b3c15d02cd010e1a58042888b1cc461d443f85ae2c7a056c15d015902ae0ae80aa81530574054412782b2049a095c159025505360ab814c8293055c0a444158e6a19821ffc7350cbd03be0ad80ee81d3056c07440eb82b603aa1e4c7310e050eb639986c2874f1cbc39143898e661afa1c2c7330d79051e0ab81468297055c0a543678e5e1c821aec72f0e3d0d6e397871c867b1cbc38d43358e621c02199c7310dfd0b2639886fc85871cc437d411982ba046214cc02919b508ae12f822b03790a361c4859b22661f62140c64f0c9109fe34e8471047b1c1428086ec846b141c1f5423184be06fc115c56b0f81086634e81f58e0a1bb20d2c09d00c1067637786ea82ef000c763413382f604b60b1825a823b17e42fd85ed20f9046e2fb85eb211902ee25586ce80df16ec895884c80a711142d0843e807b08ac1c7823080531cc439783a70b6a168c1d0839b072600a40998053007a0694266806f118e044c37285bf232a0c9429385c1029210ec14680190176315c6788d2718ea326c605813104ea22dc4dc40bb80a601bc397803d0e621b9429381330b7a0d740948029118e46540d28019093e1f5a037cd070e6600f439780530d4604cc01485b50b460e6c1c9811b0b7e01bc04a80bb088623f41958185039102ee2d885ab07360e4c05b832b0a5202ea037c13300a600f408d85bd0b8216fc399872f0d460a4c0d284cd093e00a42da85a3074a0e4c3ff800f088604b411783f70392140417a8d151a3601bc2138c1310ee305a037c5a3074e0e4c0a6806e823700f408d81330052069424f85bd0032345409487d68237014c01e811d232901be1da82810fbe1f944418825106e1e740378c55189604c4635406f8f4e304a01ecd07007a014c39787310dca149c08d86c50fa2007403741298bea17ac698406f80a600f408d872f0e621b9429386c50fa2231c09985b50052168c21d85bd0a0216c41d0839309b20b2400c81f50eca18d460c8d35234a354a01ec133005201bc01e819d00a6168c2da80290252110c1cd8177072623f419581c9089604cc39a87330b6a16c42f4801307a50676014812906ba1d940ce849f0f9e346a0cec053026616c42d585bf0339082e2f984e483eb168c2da84431ab2305445b863482ef014c2d1803d026616c42d585bf02ee0ae426c819d893a11e20bbc1330b7e17041d0839b104104a600c803d826600a401e806f9a4a34ac6948707006616f42df88c31a4500f602980290b6a168c1d2839b072605dc01e806f088608bc47e81f480df16c42d187fd00a605dc01e819d00de23f41cd8393065607240fe878907260e84163811f222e1d5c34786350c5a1d62037c393007a05dc0298133073601bc29483ed065607240e38081074e16ac1d2839b0252017c2e085bd03f5067601e817700a600a41cd839300de14a4195877f026f07f40e4406f80a61bdc099403d826600a41d385b50b62168c1d283a10726170435287ff063e004426c82cd0292003c221822f007a01bc09b8c19190a31944838427026226ba09bc63505ae04da037cd59182a1d4c31a806f026d05de0148177033a1bd445b820b11461b0401485b50b4610ec1c983a102ee067416386f5116e04cc31a88eb0f1d082e1c983a1058e0cd20cec02907260e9411785ab0b4606743d98534833b04cc02985bf0b6216ac05d41778b6a00a42d1843b0266172c0d985b102ee005c26c819d1a6635646ad839307420b1c66587d3023e1c240348725002e18d43d08753082a1d6411a86530416215c44c87b8833b0e4c1d082c7002e1e3c13d8635023e10743838d3682ef014c08ec1330b6216ac2d185bf0d4a0c7c29a80bb893a11ea029c7330e5e16c42d1811d118e014c35086a309a60b0c30e4053823a231c09980290e621cbc2da85a300a6349468f8cf102ee086422183f70b7a14042968d2318ea17ac2dd883d10762094428877b101e1f042378299017505de08e817700a600a469488c719e216c42d184d10b6a10ec00c833d1815014e01485b50b46014c0ce821908860fdc280823d084e18a460786b1183108f6029811d0b4616d4014821908860fdc28081330b7a0674463823d052609fc08982f522f217ac69d836105261cc439787bf05330bd4373427f9a0246b467a423d8432168c02985b50052110c1fb850102ee16c426886351a820ccc8d54219803205da0cfc7bf19dd0676029813302ee170401487350e6616d42d18d3d09fe329c00c844307ee1404238880911061f7c1d983c1000a17a40cf8bd080a7168c08e87310e5e16ac029882f0a61014e029811c82ef16c42d184d1023a231c01485b507420e4c16381771a4a33c46948cc1053e02e408f8793087618d488b862d0d1e1d620bbc11d118e0e4c1d082c70b62168c26880290b6a05dc0ce844307ee23946658ccf1802109c31a419d802e05dc08e88c707260e8416385b10b46134401487350e96) (ReplayFast.packedGroup 6 0x2912470c909099a238248fc6c91a35247646e8d12923700a4058839b07260ca446e87350e661cc43978afb15fe2c0457e8af70c0e33946a98d5519f61a442fd917892131ccc39786a111c31cd42da801f04f6007401488df011d143e4788393073623f4196826b04d216c42d580d70d1211e213dc8f100521cd439785b10b460e841cd83930032005c46f82cd09b2191c23e8529065a09ac13d80b11212047c56188e114d90106020841d1a0d010631283dd0b6a168c21d86510b96237433287350e661cc45c28b830cd22acc020850f02d6172248cc5ef067d245e6ac914b1a79225e20f82408dd3107c44b43418bde1cc4397913b0c5644fc28081bd05ea0d043748d1a922712ac35449118026003c44941398d1e04e247bc7310e5e16ac2d188f68d870a8436141d591ba0e941d0839b0726355465781cf19d907360e681d5191a074c5f341d5839e07545f444e3874a0e84271462b86ca12a43a0915f03760fac31582d71a29138e00a84e28f431e8430b462b8e6a1cbc0dd862b07d524362a08386920f0a7c1eb4905999a02e46af45d18bfa1cc439785d08f1b152c3c64903831a05e22e8c6e50dce140417a91c68b9b0f043998731068a17442e68a34881f07ac20748ff9a1a121461848e78052452c2d585a30a5e239c298461182fe1a8a163c3a107260b1c1dc801f04f618423b4c5fd0ed123e68db8c4c91ef1b9c37283230a6123be192879e8ed31da41f348eb80de082a471c5f9067d22964528ce68e171c2c1da48df8e6a1cbc1d283930452089c21c864482270e6c1c981130f6a0c9a0cdc19b073d23762e28c99001630c246cc13100f1235e39a872f0866191246ad1cd076123461d283930036008411748c9841205e2461c1eb038922be10081788a9f1cd4398854e914f229c6008c19054e2fea453c72f115e229c54a48af8e5e0b5c45748c1a2ce1eaa442c2ff22f11dc644287350e661cbc3b848bfa38605f245dc20102f922e62828470916f141433d48b58c5a2a8a34cc69910da4622458c6af0d3122b68c2825a879f0f3c64c80051791228e53a87350e5e228c53d48a9874a0e841cd83931406224c42c48a599da1c1c67548a38c5a29e244fcca1001630da44dcd4d0e0e352a313c6270951226601081a6912f47141f34893840a0804600487f8e6a1cbc43f489184021e12442c2d70e6a1ccc3978aa10c5a2a9a441c6e71ab521fe43c82f1147d21f61d283a107360e4c8e8487985ae1cd43978a570c5e296a43ac40b07e5075e39a872f03ae0b5c53f862d1505210e2fb884290d72f446a38191199521a66448ca3194e3234100872c8327064c5e6818d1785064e0c58193198d21966538bd10316332a431c5530a690ffe12483fe90c313d427683be8c2719443d0861290bf1084102881290bb301c60485b890b714ac23d45d78d5e175a409d13b227e1fd441a881290af36b4428c0031da9213620e83e6909712ac1da48498f22096a31bc6370d39210e10091d6908312bc2364813902606ea41fc81d1bad20f63fb837b079216741d3483b893e20e6295847c906f02ac030483388260ed2147c397073a0a3a418c2a104bd20be1a8824307511f9637686e70aae1f92416cc7b18f20ea2415c223133920a66da80031db91a1e34386ea904f0a7c12d46718d5e19c2412c45f0cc5208e2d685b702b20574206805e90430a1c384481d80063bf23cdc86d0f351dae20f83e6891f12bc3b54153891e054a40dc28904cd20660018ed6902b08041028fc10032394a3b4c7690ff5204e1f3860b0c75203e17e8230901b1d0442a4803883a205a400c50108fa127c89147fd80163c123fcc073004e36623fbc6eb0dce0dec0a147ed8dda1b941a783c88fcb0d541e4438985ce0e22167c00b1ded0b2e167838d05951f7e17e918a8fb336940018eca8faf0a848bc403f8ade00fa3e9c19102f51f46153829f1c711f3e6d687cd801e399a3e2c5010f83127c23e47b9801635a23d8c5150a3e16e23d3c6eb07920e2c1d347a1a3b60e1a3cbc5bf1f251e4e04f805c8f1f3afc0018d988f13107c3a44787801600146bd477f8ca217623bec0051bad1dee7d984851d611de6242846c8b27141c2c9476f8aee1eaa3b5c2a7019d1da63a081ba8ecb025c8914763840a06ea1d7c41d075d1d6600d801f1c751d5e0ff8753854e05f23a7c8091da6033a3a2c1ff02f91d0e89481ba8e7700146b6472b812e0eca394cfc10e4b002c76a47239f821c860028dac8e3f07fc360c19123ad1a5e0ff81ba86d31a6c34b872706d21b040a9471d878a0eca38dc6af0ce51aa635484a88e1b107c8a783e68e1746a42364709861e09a2381c413067d1c0613b825a8dff07f43c246fd88c202aa37dc6730def15043dd46f584da05ba36cc37902991b4e2428ebe8d9f002c779427f895609fa2c9c3eb0b261982366c48504ee12ca140c1fd05011b1e35786c3a3aa137434d46c19006226a35fc5c720891af614486b28d6b1abc24286728d670c8c13446a9a33211b2336c66d04b91a961fe83e68cc3141c238465f883e0ed201fc14f007d0be631b82f88b2f00a42cb465380523362327c029115918d63ac804682a31cac359412182a204820aac7270e15054e393870c8137055404d40e182a60382319c7cd0f8918a63e6877c8c3b1f343b545e7904a1dea2ddc8250ed1)) (q (ReplayFast.packedGroup 6 0x269c1688268813323c41c9804f073603c4196850f0b460524028862500aa104c46e87350e620e9404c811f13be270c05886cb092a09a46958c67045606d44d182d182da07da115c8dd22261cd44d9881f11be12d404a8d60823f0e4c07885a30292237488986250c5e194468d833907260e6c1968731092a338c4e285bf0de233a204cc8f10726013c1cd80f1065a143c2d1814900a2189402a84130e6a0e948a58435114a08b40478205135626cc181811e809f014402a84130a1e23c446e87350e66168c1c98029229610d40a6808f0256013c6aa8c671ac2321c2f581310132047c4ee86910d1e266c067411f91ba35542f5862f00f215dc254409991e20144014914b00aa10d4047850f009e319c0958c87026223746aa85a3072605342a1811e809f01540148435025623c4028914b011e143c312841311ba013c04c8c5f18fe04c489d820700f201d40138209179e004c664409980aa00a402880990e0e011c0198607023f01141f6811e813301540148435025623c4028914b011e143c2d18393029a104c39a873118ca321409880991aba1bc401989df0c5e189c0eac57700f104ae3688194813300a48a58d1900a216fc2e38707008e1944184408f91ba304c60d8c190e0e011c01986510de230442df8c1680a3015404787730e6a1cbc028807b8c8e3452028c05105f2065446e83a50736237c435807b03ee08aa03dc05500f610e468a407b8b82171c478839305f206541cd832d011e237439987311826306c03d8c1701321bc4594408f80a2015417c819511e211a446e87330e5e16d42d883a507360e4c034812b03aa0cb404788df045a10cc11581f70b8205b41e88269030a004c351839f123508ae2d5839b02ea0192047c39307360cb403488dd0e6a1cbc2da8647011e353c6ad8ce7122e17c418241d583aa00a2095c06905ea21fc03dc2f500aa0be40ca850f11e21cd42da83a1072602c4432826b059a0614010808e80a301543b8850105f20654209850f11e20e6c1c9822b00d201ec19682d1086617840fe88df00a202c40c2826a80a30e941cd88dd03f216d403480a90b5604ac16d91bb18fe2f8c0288c6c85b70e941cd88dd03f2317c6268be100a3074c02842d1874a0e6c46e81f907260cb42d1814918c2320467382db02620b444d0407b845601543b8850105f20654209850f11e2237401488d71a9e31846ad8c810bda04c443f82f501fe1dd42f391b9111201e436e81fd0de2071403d8d5690ff00a446b88e08457015411587738052235c21a8c1484570be40ca80550a1e23c446e85b10b460e941cd8393065a07e4115887f087210cc5fe8c031816304c60d8bd909b20c0c3b981d3148d21fe1cd88dd07260cb46a78d5b19ce35642f882d1060b0c14451422b874a0e6c46e81f911e20e4c17c8195065a1cd4398872f10ca08ac46f86471a9e339c16d890884571ccc39786a3052623c417c819510ca237439a809510d6191c6a78ce705b633f42f8822a90d71ccc39781850d451dc61fa82f980aa143c47885b10b460fb417c847d08f6127c36884350872136404287330e5e1a8c1498d25005216ac2d8839b07260444194849d012a003c2df886b19960e7c06146d18b6a01541f6847d0a1e1cd4399872f0b62168c1de802909b2023c351818511bd0be602a83ed0826143c47887350e661cc439785b50b460e6c1c9814903aa00a419686d10d460a4c432877100d2023c0fe88df012a21fc6768c6d189a04c417c487f91ba21fc6aa8c67190e17c4449c1310edf06fc3b7807890ff17ec43f8231189d21fe2fd81bf0f4a46e403c8131046231ba432c7350e5e02c404a88df0c8e0b4467347718da207543b88d148fff1bc452547718e661cbc35182930052015446e84390bc2300c60981fd11be17c404a823118091b460ea850f0b4601541f685b109b211f217cc9c1138a1b244e341d591ae345208fc3bd08f9015628788f108d223742d183a507420e6c1c9805511fa05240ea832d0052452c1f986d1038223d40fd811f00b2318464089170116305400a802102620b340d3886519960a9c4ca411f8ee2168c1c9814911ba1cd41d283a1073607ec02c808b00420b3408f8d190d221c1c5698c1b05f223ea08fc3a107260b34453811e8da300a402a88d10389075647e805511e21b440ea849511c200a224ac7330e5e0e941d0839b0726339c67680b104d60a4c396914b0d42025414c849f092a2162396c8dd19ca339c45288cb008e16fc3288ce283ab1b44287839311fa23c41d081b3016209a413581d503af452c01082cc83ab23c447e81b300aa0b441d2839312420754396839f03ae0614114472d8e6a1ccc2e087ff030617a20eac92100aa0b440d988dd074a0e6c1c9800f002608b4449872d03ee075443f472d8b8205ac68d872d060631f20eac1b311ba0752490c05505a206cc46e85b50b620e941cd839307a20f4c2e0800f03ee08b443f81d583aa0c0c63f81cf18d11b461c98055074a24843688923036608a400c822c9247194c49086d100aa2342465cced114a232c674492180aa3452470c8d103910c1646e8d4f0e661cc42e385c11aae0c146a348a391ba353c65381cf22e1143e47883a507360e4c470805511fa007c014832d0a1e02c400b822d1a2a1b4636888a28a1f238400f80290a1d24265248a4b0c0e) (q (ReplayFast.packedGroup 6 0x45467f809506ca048407a88be822b24742f5808f0e5e1ccc350849f04fa33bc04981cb011e1b1402785ab0b46025407a81150256237c0e3816507ed04ae01987350e6222d454941158126072c07a85ab0b7e16c402784930c4a1cc41d28393086a08bc47f8a9681eb07f421f8435038a22a204cc08f123a17ac02787330e5e03d433286f101321c1c6a586a10d46127c149827d19ee02541a18cc706ca470c62a817d182210d421f40f58126072c047891d0bd635242e38ca3039e338c0e380f500661c1c6a5872f0e661a8424f82f504fa44ec67b8805063e1b742848c7c81eb17ac399872f0c12011c38386c90256352a049c08f123a024c07a808f123a024c01986f1022904d669c85bf1a7d024e02780931a19048666385bf1999024e0498121011e24742f581a90d921e82095c1410d410486397873301261a8424f891d0bd60fe41fa85010cf5047e32a86268127023c48e80930f5a011c30380328127024c38380330de203d408ac5bf1a2d03f61e085e881eb011c32880990163171c1844099808e00cc3288894812717ac1c3861323b6352c30b85bf0de23572047c72f0e62023c3728d1a811f024c04c808f0a0224742f5804f0e621cbc2d585a30a661b9c47288c701623384662912f05ea24742f5804f037e081400c8c0e81630bd42f58d190162171c66c91892276446489f8471037a12ac0e78c9b00423222058c2f50bd6189405880f523aa46242a8911901fa31f408a8c83026a175c2ea818907821cc43998735176211c48b1849f1572098447440fd8bd644ec89f9189223215ac23881bf08de06f407f80fd095e129c10282030a9207440e9813f0f16479c09084851a2d03d62f587350e661cc46748ce30ca21abc0238bb123aa46248b1855122322ae42eb85d508e2098434a8aea8163170466c913b227e06f40e78c988133023c280891d009e1cc439785ab0b460e6c1c980930a661b9c47282f5064e00a42f58365095218cc8cc80b1013233bc2e080f50042241207ad183193102662f584a923320d9431980f522f2097404c85eb0e6a1ccc398847108de047c32880470d2a35748b1866b1761047e6a48d4b22c61a5401940b1816203d60108cb681631ccc398825d04da1a2c23f846f013300846624093811e140448e85eb009e1ed46a18d612312446423888bd095e007c633408f8a0224742f5804f0e661cbc350849f00a219ec6a140518e661cbc35182930d42127c280804f0e6216c42d186e711ca1ed417a805109a6023c04a8c6b1896024c00d8c00811f0e4c14983a507420e6c162808f003202643df8c0f012620b204ccc6f180a024e09880ff239e033a047cc5b0f7e313a028c42b00a200a4089405593e23152028c7330e5e0af4351404f91ba344c027805100aa143c47887330e5e16c42d585a307360e4c04c812f011e19440498529022204ac23e847b065210d424f84d9012a1a8c149849d001e16fc2e3839f179a328c6908cc70316030a049c051011e194404c88dd009e444c4788731074a0e6c1c9832d0162346c049862f023e07dc07a8c6d18fa31a42df81cf0ffe320a07ac8dd2226194408f80f51a2e16fc18440f587361cc42d586f110ee03d40ba897e823f17048a08ce2812723c4027808f0162346c1c9839b065a0264097805511ba1cbc1d280330c0e18243788045149a0fb40fb81f900b6171c0498c8281ef08148a040b191e20e4c027839b065a014431284951a360c0c639408f813204bc02888dd009e444c3128055082623c4399872f07360e4c023811f065a023c1f680f7016212541358193034e1c1c1818c7511b632120d3c12f023e01544788393009e0e6c19680510c4a1254058826b0326237488984130e661cbc69581a70d42025424f8cd10402207a0d3c0510b4616d402a862504f6110a0c9c3930a1e0e840eb40f7808e237439a87330e6216d42d883a507362c945918b030c1a29240fb81690b8e17040b68aad0cd2357c6a487070e9a35748a583d0811f04bc08f804706da064c4788393009e0e6c097811f065a011c028862500aa1cd41d2914b086a2294116808f040a153c53c80f71539064e23d847d11e20e4c027839b065a143c23483dd0b6216ac2d184d90d1a064c058868904d1064e02387350e622c942258b1a823f013c028862500aa143c47887350b6a16c42d585a3074a0e841cd83930a520444095847d08f60ca421a84d9012a237c24e800f0b7e171c1e981a7073e21a40c98a0c8133015428785a30726026408f82db05a2013c02880550826143c47887350e6216c42d1839b0726277c17c8529022204ac4ec847d065210d436484d9012a34ac6338ced19a2080411542f98e6a1cc44ef839b07260cb464386cb13850b6e04c804f00a2189447888dd0e620e941cd82db05f2321c63681150b7e170464181f718d21bc40e789a485f3047c028862f05b6013c02a850f11e2237439885b50b6216ac2d1839b072614a40ca810b022204ac23e8329086a136404a841111be016c4da8609133d0b6e02a850f0b460e4c168411f8132013c028862500aa143c2d18393008e00cc303804507da047c168c0850299047e02380330c0e011430488dd0e5e0e941cd89a703ee07e402d85c10216045204cc04f0a1e23c446e872f0b460e941cd839301e205241968099008e00cc4e386090162) (ReplayFast.packedGroup 6 0x17a434783b71735011608a80fd01ea01ec68a88dd0e6a1ccc08980950b9217a40228047023e237402781291a321c1c0958d1a823f1cd4399872f0b6216ac350914b076e124c5c182ef16dd01162da804f0b56237420687330e621cbc2d883a50736181c022862f023e1a848a583b709262a1411c8b5916aa07dc0e086670dce04e46af411f8c0e16d402785ab11ba103402281290f5a346c398872f0241025608985b5009e16ac46e840d01ea34542df81650ca2181c022811f012a226a08fcd1501ea059432885bf022a044c30486070b6a013c2d588dd081a0114317876919c6199407e87330e621cbc350914b11ce127c09a86e51a9a1b2408f416582ca044c02788dd022a3454094812a82cb011c08a80fd1a2a05943d68d1a82cb16fc68785ab009e168c8a5852f0e5e1ccc3508047123e1cd45bd83b70f8d04e646e804f02521c1c3648d5d229606a469f412b8e5e1cc43ad41218dca023e280808e822b16d42d58d150226108407e85b10b46006c42e4113809e01ec44f40fd81ea01ec46e804f1a2a04a4398872f01fa1b9c17a811305ae045409081cf223504860148cdf083a0a6208acca1083a326a089c07b07360e9446e802903ee013c2da85a3087603d439a87310b56044c52c8b850c1610345ad411380f60e6c1d288dd005207dc02785b50b4610ec07a8d150b56045403d839b074a237401481f7009e16d42d1843b01ea345439a85ab14ae181c08940fd809e342403d88dd01ea013c68a812901fa0b5c20e82991936073c0dd913f009e237468a8129227503f603d839b074a237401481f7009e16d42d1843b01ea34542d580fd10f210fc08ac60d0227103411c40fd809e00a407a88dd1a2a04a439a87330e5e204c89d91d50e5a0a6441a91430d4219e424f8ce301fa0eba07ac8dd047601ee48e804f00f63422064c04f1a1101ee2e08d1500f6343a04ac72f0e621b9428088dd009e04a4316808fa2a60f8a03dc5c711ba013c09487350e661cc42d585a30ca201ec68b804101262ec43578d192296023c6868d1b0a5e14145d3409387420e941c9839b07fa1edc2e38d170e6a1ccc398872f0c1a1bc468d86e50a02023c68c86af0c56299c0f18cd8811f1cbc39886e705ea1b94280804f0e661a84351914b093e0a4c68688f7033d01ee32885b5009e16ac76085c10b8e1cd439985b100f62d8c50a85d3165e0f4468b87350e662d8c2d885ab0d5e023c1dd8492811f1cd43998b630cce2d7203dc7350e661cc45b28a170b9e2da2028c3a50742005444c404f809e044c014404f812a023c02788dd074a0e6c0fb85c102d201ec68d80511a2a1cd439785b50b62168c46b864707a2134468783d501921d2a03dc08f012602541cd83a511ba07dc2e081690b62013c48e87350e5e16d42d1807b1a2a140446b86450c8e0f4420988df022a1344064874b07aa46ac690407b811e01ec68a88d71a0d01ee04787350e5e01ec2d885b5012a0e6c1d288dd03ee17041d583d1012603d41fa83f902d2171c02785a311be045426881210de235746a484ab07a904862f8809503961e8207ac08f19ce235c3294095809e237439a87310e5e025407a88d70c8a191c01482990826237c67281150c9e0ed48a181210a021b942ca8cec8243025407a88d705321cbc39a8645082600a4027864711be045432791ab01250146398872f00a21b9204ac0950227235c07a40959a0e023c39a872f00f606cc02788df022a178c049808f11ba1cd4398872f012a353c3228413076a1f8c8a1911923aa17ec6aa888d0dc9025602781b311be045468c8095022618242d185b1009e06cc46f811509a2061431a41138b4616c402781b311be045426881fd012a023c46e87310e5e044c6a784ff0be2299489d913f03720bd436588828227168c2d8804f0366237c08a84d103fa025446e811302420d82089c72f0e6a191420984390366237c0fe808f022604862f8878482271ccc530872f14ca1cd452f81fd11ba2ee46098d530d220ed452087e102fe081c89f89e700ee01e40db82dd0b9e08fc229836d06761f5204ac1b3011e013c46e87350e621cbc2d885a3012a044c32388df024204542f884d106c2298a089c1b30e620e6c1c9812b0686044c67e83291ab60bfc525412b8e6216c42d184d109fe298a090c6ff012b025409085c11a1d0456399872f0b62168c1ec40958e6a1cbc04a80f50c8a191c20981150243237443e81cf1a2504560d988df0b9623742da85b107a2048408a85f11a2504862e5819b0b99045601987330e621cbc5a781390b9e34643088a1081eb023c68a4095811e237439a87310e5e03d43238aa31a9e073c65380950b2d03d62e581b30b6a16c446f809501ea05fc1e8834481eb1cc43998735176200cc46e872f0d462bb43488d53039e32b204ac5cb0e6a1cc42da85b107a22d2c0cd8344811f023c049c04f1a19023e48e85eb0126194404a913b0aca183c1fc808f07ea14040d4408f923a024c328808f0f5a011a04cc2f50a021b7204ac08f123a024c32880470e0e346432880470d9217ac0d44093811e247404c85bf01261bc468b4093811e00cc3838d19013217040478093123a17ac02787330e5e0e941d0839b07261a8424f827d012a00a41a189ad039e324204ac91d0bd6023c39787330d42127c13e86a3052602642df80930396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174612182268b9f3a3c74b841d1d2505fe122837702fe089a2e6c01501bd16e6371857f06cd16d68e6821c8b630e1c2a086748b5717dc44845a38be623aa2ccc6270c75165e21c83f68b2b1c1c34e458f88160fd2019d13f0065163622486388ad714148ae44b98956241a239c4730b1e12e21e9c2bb04ce0aec38883d30d4612dc17684f10cfe21cc1d643d3861e0f4c1aa82648acb0b84166456189561de22a7c24303f515262ac81748a871b4c7fe45318ab2069a287c30d04d113fe185826889c715ec26940ef85d613e407744db840a17dc31d42f980b60be2126c2ed0d020eb2056c24d0159135e11081c8845b1084104822c89a30fd422a83f6894f0c7c0e344958b1a0d7210ec5f70951083e10e820f023d074622a813908fa074423d449386320adc1354465863a0d0c37644538be612a2225c5f323ad10fe388864488570bd412e4415843619221ffc5eb0c250f8e256829d0d990f66256829d0f7d0f5614e817c87a70c3c37343cf8212156402b43c78bea21321ddc4db0b3e135a0f9c2e3048a05fc0d7414b8b1a053206ac0d504d618541b9814b099207ca06ac37901aa052c0f9c58108f907c6284846e83df07cc0f7811e83db07b40f8811e81670d5405943b988720fca1dbc4ad08d90ebe23280aa875315f422143a588be0ffa0eac1d510a50e860f181c6873f0b241e4859d0aae0e9c376439b870216340a54217838e07240f081db042e047a1c9c459040607140ed81e50cc50e26173811e82d315840b443618b3a10421a2c57f0dc60d721a1c37f06ea072219ac377196105a60b48335069e071a1a0c37b06b90cee32283318c9a09261248662865f1bc433a432983fa0712184c325021d0c160e381c506e2091408f42f98ac6015a179c55f00ad0bc607a871a85df13b426c42dd8d461aac27883ac85b716241b342d7869a01720fbc6af03ee176a168c58308f90b1e2558592858b149c23e42a583920d2c0e242998436071213ec42107d509ee436884e84970b9c2e183ac83d307a411fc313038d018e0f5879f00c604161a6810502e908ee0e4822b038903561bc80d50473161c0a6422d87d6166403c422b84960d2c08f4225895a46aa101c4590c82092420a41f7a39a21120ecc587028d075e06783b50c3a1f9a0e8c4ed039b160c09041bd8bf622120dcc7110d4106de29383f483630dcc2c08107029106a6892914307661a4c0bd41a786ae05d20cfc2470389066e34f83888327133423c416986b2188419a4165838a0dc40e341518b52169c2ce80190042134c09c81350ab2157c23d41398aaa156c23d413580ca017c095c24d015500a6014882e825300a43d840c580520312090c0290b71047e01483a8822b0cbc1c5833082270a74104919281fb01bc31e40f5a332219a073c2ff22f503262429160817347542a8877e81630c940e34095832205e2049c8050db90246402913f037a183436e408f860606fa043c29d04b501460378678809f1bc43ee86dc808b0bfc118404185fe4502019c5f1227500a6064803300521cbc39886e71a3500ce02788dd0b6a16ac206808e80530114043804f0b6a16ac0148ec103c6023c0e340298e6a1cbc019808700521914399804107720ef4028808f0bd21a846878033010e447c014872f0e6a19141d08393003e0b1c166826a811f011404380290e6a1cbc01986470c8a07040308015012101062fc83f90081021e39a872f0066191c322804f0b6a168c07380870879011639a872f0066191c0fe864508261cc402286e70ba2024c04a832517d20ff4397873500661914209864703fa01142e887310dce1b9404985ef011d025639787310dce0bd437285010e6a00cc32381fd0c8a104c02785ab0b460e941d0839b072602e4298809518da21641128c03237623e204ac5ab0e5e1cc4372804f0b4614c405c86e705ea140439a80330c8e07f43228413223e08846358c01237646dc625409391ba339488f88c7064a0a946644047831a475a022c8dd008a1cbc39a80330c8a104c02389191aa9011e39787350066191420988e2808b0e941d0839b072624741fe87b680831cbc39a80330e061912019c04f1a1201042e08033008a33641d0839b074a0e4c8e881cf068100ce02085c100660144014404591ba01042e0823a8083237402085c70476345402386510089011e0588040808b00cc1d283a10082171c2da804f0b562374206809301ea06c439a85a307360e4c023804507fa474466c87b7039e0694220822d12220bc2049c03311ba0e941cd809503ed011601983a5074206c402788dd0e6a16d42d1839301ea294c0e681a5088208b411c82d7150d01066878d1511ba344c68b803301fa05ac2da804f0b563b0402287350e661cc42d886510082044c0498abb176219ac24e8b8c82271cd4399873116ca2d8c3348aae81fb076401940f580660256271802880f7141c237404591ba17bc0948d4e80671cd43998d1500f603d40198651008a17a4184404581ea00cc68a865101fa01ec1e783088067011408a80fd0756013c46e87350e661cc439785b50b562ec45c28a3105ba00cc34686a1076e2d2c1a284e702a221ec1798095081a2d9204ac44d078d00ce3988735008a04545c28733176200cc07e807b012a16fc68c868f1736443c1a28d0e812b1cc43998735176200cc46e85c91a32) (ReplayFast.packedGroup 6 0xcba1d3c375074d11d6340847492f33cac14e8f9c92ef0bf41808fde92eb0bf414e91548f771eec2a0871a91d723ac2de85c11e7925c6104807892df078c49c83a08ebf230c3af879e83ab04c421081d492db17dc87f496b840a01424b4c277115919e62f5867892cf073c0dd45d78bd6175a3e1c5ef0f852596296858e92c327c43a2495d8bea17f4845495b8a5a0fd2342c6850dcd25661ac86e683ab08242f581d50cf124e60e2875f85ea1d7a3f8d19910dd1f0e2f889388f6b0fdc3da83f48e1b17c42f58eea8d871abc25786c28de70a7462a46e985fa032a2a5c1ff2325140e3ce87c30c5d12c61009192894b1ab438286a0890f1a9c1bd82da88c70a842ca43e785f20432119c48508dd045e098841f0bde1c3437483e7096212941e187f30fe246e403a80790466026c2a5848b0a06121c08b86f308c5255e256867a92ab0b9c1d6495380163a8a4a8c41f091a197a2ebc6510bad253e0058ef4929b127c32f494b863a0722478c1311ca521a643485c111e1252686085c51fe525168c480c9115245f24a1c0071c29250620e8050927f17bc1b2493d9df616f477c493b818e01e249cc5eb20fd24de2f590c2926b1cbc30a814b0dd924ce2388931819e03e412f492f883e164a3cbc7970b8224ba3cbc7971f1924be2e38fb8925b17b4787492b8b8a386a494cf850b8a3eba493ce1f000e3bfa492cff90b863ff2491c1d31391248670b80071ded247e0038ec4868f104c1a3491d9e66171c7b5491b8a02246638886ec922f38440038eee9223240c482c0091209240e7008009120524267008905801637d2442c8850d55240e0038ebe824f049c1a6835786ae071a47fc0071dc523ee6ff80071d4511162e385c50a5a02c419283f503c2111247cce1b000e3bea47bce23000e3c0a027c5ed009d23d6127866291e321a42e290d691d73de42e28f3a91d3194431c48e7890a0eda472c5c320e5238e7c2800b1d611d3613b874c91c312d415081d691bf0a743a240cb83fe032a12cc29d04b123760d7816e91b7068c0b746178c2e0d92261c6b90985224e21382051125136e32884da91af14b41fb48d180163bea465c5f10bf6409a463c0051b8922fe7d185ed1f4122f60058eee899f17b426748738a5a21ca45ac20700f122a62b6867585ea0676280819d0ce9229e21c84d704420fdc371864c914b41dc7db82fd2141228e2f585ed21d9227e2f684a89133226483785f721c122662f5889891370d948eb863303121bd412e48998be241c244ac2e10d4d224614981d6911b47348cc86411089222e75f80051af122262e08ef8910b1c1431e487d853a21f2441c845019e21fe038817c90fb033c5968ed30fc62024327487b9dfe16fc77c48798e22191a43bc7e71022193a439c631064a190c37644c3898606e2435c86b0bd617cc813486ba04617b481548699fee16f47fc453b854214ea316c2750bd618b2433c63311152196427878e90bf002c0028d7c90bb00140058d7e90b30c840e34241878a0902429c4ad0a0e46aa31dc5eb0bee42122ebc63b0bae240a222c4450dd5213e002800b1af1213615d86a686631c44198843e908b12b41da482f84420712416c4ad23660eda32ac4ad0ca91fde28380c8873f0e7c3fb481f890a1aa2409c4ad07651ffe72987dd801638b23eac05d00c2158c0ba41dd83ba071a3e3c60f024210b41f94253849e094c03047bf862a09ac1bb81c886a30c2c1a881c68f6f0fdc1f9857b0aaa14ca3dac4310c1d1bf602e86fd00c91ec617683ac8ecb17d43b247ad82b2057402e47a1842a061a24ec4ed093916c637885ed0b611e2e15d81868f0b0d441a481c68eff04e42ac80648eeb118420646dd8de21b723b9c37700511dc62fb83648cab17ac32a436f86de047a307c4050c1d069e0d380608ed31abc361434f869a05d2199c6e1069e0cca3adc2a111591d3617e825c839b0fdc26881cc8e9716742cf849c8e6b16a42d7849c8e671c4437247318c8a186c372472f8b02051a396c5bd0b3e1c5c355824b0d410b9617280ea8aa711e42a9847c82a3004c0a8470386fa053237fc5eb09511bde12380aa8aa7154c24e46d3897a0482161c55705851b4610d82a48d9b1bdc33a46cb8e221a8a1f4c50707d11b2615d82668d3f0ae4133460b8e22182a348c3f709a21624221468f86064472344c3210f3d1a062a9855b07e90e1627b83848cd30a9c0bd879b1201199e217840507e519568c484a92232194e8e6864f876a1906209888d07ed07461908268836f149c0db81d107ed18d635681b8871312dc0f383890371021e13a808689370c7c13444998936169c24c462f826e097a316c29d115918ae149849f096d189e28285f922c1185e8e19179026f05f417a8136885710ac0e346138ce6127c14986ad0d4d182e2c7860b07e9184614987050d55079e0f3823e8c1f102409040f581ea19ca306c60d0bf617c474c460d9cde17b4736460b88121fb2304c4f3077d178e0ee8211038901462f58050812317c4048422d8bea08b205cc5eb0171151e2fc8546835b17bc42f4151803a05420d5c1ad073a06aa2f0c21b0c9916e618f8110892b0dd42dc42f986ae0be2126c4f704990e061c0849482970e040a5419b89e2066a1a2c375068906a60d485da8a730d2414845378a72167429b45d7906a1e622e9c2bd04cd)) (q (ReplayFast.packedGroup 6 0x20437b4227848a089c1c681ae944f0b840e481c7066a00a232ec2b5062a098a1b9c711087e0cec32e88248217042c1b9810e863719244d8864481a7034c0884311838e071418d8311144d187e30f86e6945b0c9426b43098a5a0c22515c2f50741103e294840f08f9289e106811e8eeb04e43ba4673921a19ca207c529081d1c3e3878e80944b149c23d468584c21a12511c47d081f103c23d4a21902e12d43f1886d08c5067e1fa8139033d283608380d513e50f8614a83e109350ebe12383ae93db15f422049d7865604541b881c493630dfc1ae452f8afe14ba4cad0bb05fe419a4c5c5dd0c36198a239c46b0ad211ca1b9c373029925ce2ad845d02410166230805892bb131c23e49158412080473748c586920dc408f47c383b60c140b747b58a5a0c9437547ad883a262a29dc53b10611b4e1e290908c7f3d1c7a784ab1e95150e2a18ff485b718fc16d4697a0d61214771460fa19a438c2428efa854704c4151410793e61334056810708f9161e2c0858708f9182614e85b782fa2ebc067435786220d5a02ac5f300a916ce2f9842113da0faa2c6c6510b1a47522d2c50522d504764c8811d132a17bc84144a5a38205e2108c6670a320482057c0af0421103e05789d6839b02bc0e64217815e085a1f0c0af07c1087e057821e86df02bc1b743cd815e0f321d1c0af0c110e6605787b4836f02bc0db4391815e183a1c4c0af071107b605781ec83df02bc0f7420f815e083a11dc0af04750c160578304845702bc1154029815e00a2094c0af0251031605780c4824302bc090411f815e047a10cc7e504d107e62f686f1231215b4443866f094a1b6a0cfc0af07ee134423e84370da5059e14a832305260862056c2bd04d5016602c80ac815302a40b3819e82bb17f41f5415b899620e20acc7c312b9055e20e87ee815f28945f5840f1a16289c0ae81590732301c0578c71144207e402e40af944a2fac5118131185a01a40ae815702b20e8c1c8815b0006002c5e38c95214a004c66b8227197607fc4b980af1189103e5128a2717d616943d681f9881e07e22d2cbeb0b4a301c1ccc00f073116960ae81590b4a42942db45a580d21eb40e58a27081634442348a23141a16cc2d2815707460e440ad8cd70be230b40018bc70026005465d82271a0a134c0ff84ad0d2e26c40608914944f289c0ae815900bd28a68a8826a944f2fac512c007185928860ab81591441288e5068c52944314a40854a1f853a24e2352c5ef0d492876190826a943712b443b4a19884217d411a47fb8fe61fec50bd125142b1d04508c7450ece472a460c8c12395283e14f8700941b00441cc4a0b85ea1b72504c19101711396210820509c9281e21e86488d2f1a5c460d1270e890e666168003178d07e62db8399074617140fc48238b8e0eb20fcc82303f11d8e2fb8762837723040dd45b7992a002c61645ad884e0ed2207c5b70b5a103c206489d806e2272501c375065927be141826693cb0dcc4f2485989e603aa3d8c57f08f90b2616483c90a2a157423d477389b2154a0c1c18302dd15d627b847889f3109c31e42eb85d6099a279c4f309f211e227fc6a313de119e27887b086d70c0c17f8f8285170ddc1b8838d071609ac145435388ce15d42884297852e01ca179c35305e504f61b5813c86df0b841b743e185c221643b983e086a30d4427f421f83de010a108c21f042128065008a030a0e14248644a03a1aa142c85e4a019f6e3eac2828fa89327264c7cb8f8b0a0a3e224c9c9930a16142480749ff862a469a4fec47d093a11ea4ebc68113ad27ee2aa83ed0a6927e614189f7855a099a4fac2bd0d5527ce0c984cd057a174c00880ef81de03624f4c9e90a6d27be15d86aa8acb09ac2b2826893db1fcc105c44904150d5e1ab810893d740f482284851da927a6299855507e5279e08489e586f209aa4f1c1e1038d05d62af817493c30e5c0ba49df863e070a4eec31506420d724edc1db041a07124ecc05f08b601fc09a49d789da07324ead071041240ba4e9c49f0d5525b60fe87b28f8f090c3e342f985f2042222bc5f112c10216042811087e3115c1f848938bee224a4aec95d12d926462f88990932f17c44cb495d8bde2572047c5fb011d273e10085f702891f1e088837d045d18263e385250f6913f627e8608879b0f3406249cd8a020bd409781109397140408847c78f6a146c3e34853883e214a4e4c2052345271e32689c58726191a108c211023d261614e861681e72c4c4c280f313a1270e27686a6938314244ab46dd8bda1b724ddc4ad0a0a10748d549b9883a02ea4dbc4ab12151cf62c2833c88db1cf423649b58bee17ec7be49399272071a433c8670dbd26ce0ff8e94826f04dc8c549818bee2602403c5f3100d25fe2f9897e8eef1ddc8d049af853e1d142fb89f0935b04c410489a8934f0a7c62a496d92da41f24d2c0db0199268e83085f320bd26866d585f31b49267e80785f9203526762fd85fd21f5266e09880fe932f17ec2fb9108932b264408e908c932317ec2fe9100931f36242fc8d7c931b08140df44b1853a0bfc258498b840247224c4cee10bf23b624c3c58506cd25e6150897893070a74150905a890f121c3504981a3aa4494100875292ff4624436859487e316a42d0845d0a660fc24bec1fd23ad25ee35b86a0808b07fc022432f84ee) (q (ReplayFast.packedGroup 6 0x2520cbc1970332047a554c315023d2a9e14f85028b6f04c40ff85b695472a8c1354aa5863209ac134837b15471a143f24aa18956197a07ec5f501f92a7e1a089dd04d52a7632386490b120d7254dc24f0c8d1c9e0ed8726841b0834185811e8b1b1c1c2c6446788ce1a8a54cc5f906c92a5e00a8228952300146b14909801637da384c8f90b8a24221aac2c906aa1c22547c5f123a92a3610d82bb0f16099c13582e9062a08ea179c47b04d20bcc08748cf884e233c4c647398bf61ce2022c5fb053e0112398c4ab10ed0a8e10482a2819f12b4067465786e60fca310c19b0e2210fc25e87310cae04a22a7c5d3057a19fa1acc3590c42153a545c2e305d2099a269c4ef09a506c620583b880b3165c1dc843909ae08840d881c500b2022a544c1e305312a1e210820523912a160e483f705ea2a0e280899a8d331abc34c467f8e2212dc33f86a28ab3109c40b452f8702042408885590a5d11b6098846c950338140038ecc94ff0bd40ce48af832222ba53ec303009d184e13b848512d2184c3bc4a79853a29d64f887d28b1b17ac2c642a385461bca0cec19d08dd29ce3af890281eb121425b86cb093e1ab407a8778846b17bc11a4a71895e0a840674a6f8bf617f48644a6b94aa3fca534c0011b31299e0018dda94cb001c7034a638b8a1ca2530c5c70e51297e0018dcc94b73fec2e390e894b3000c6d64925924a171c2e290e294af3fc42e290b294ab171c8624a5380163fc211cc4210471293e2838232949b0d3c2d480aa9497000c6b64a4998aa0824442c2931109291e0058f0094730a7451c4a45800a36ea48dc2f51235290e092840c94830a740a241f585ea07d21b3c34306cd28fe0058f02947b002c77149d5832223224a3c9d5128e399a4eac9d503fe08148214a3b93ae071a4f3c5130241270e26083be83530f140c88551035104162ac810492f3090c12387d48f870bfc37886cc8cff19fc233447389be11ca077c0ef04cd020e2958082891b17d424641e183c2270a227c421089d1eee24287ba873b0e743e1456b8bf215aa369c6d31b8913fe15d84fe92cf02fc4bc43898bc60e22216c433085915e62f889668423148c108436d862e279a10fc371043d04fe1b6813e82ab15e40aa498d8bee26324fdc57d13f5278e18589e292e713d44b943338aae0cca3b8c6a70b0a1a8a3b1c7710e821d8a077c011002e11e406a80ee94730a848234037a2860ecc8928ed3019a00dc0bd4a37807a091c0b2822e8b9b003c2e64a3588b21932519c71105b904fe2bc813e928f251c7434a29801638aa4c5c29f05423d324c3cefd04023b8a4a3c2011cd506ee2fe81ba91db3bbc242909488e714f423948ab8872235a44ecda900063b3231fc63f113a4144256905a913b12bc25a904a90cf3dd414f8f5c826718cc09943a78b0a0e9a424c5550af604823bbc4cb077d1b36366825c892b0af405684cd092a1aaa246c41d091a448a343c57b09b2169c29a44878a56216c35983230d0d11d64338830885b132c1628487085a144c23a442d886210b409084f70489082e2f9898d040a082c3d241f18a121ddc0f8480d823e07b4393c1a102dd19e618e811e86fb0c7c5134263863e098a11cc2050ec6203433c4083864a18c4088808306fa08e21c1cea507063ab238dcf6b1ec61214751438389563a9a0a9c727070500d63938152806300c444e88aa806300d401889468d2f1a5c839467793160e5c1ce8677075a169c30d83c882ab0db40aa45758b4216bc269419b8372170c0cd84b684970824028419b8b7a066c2ba824a8e171a9c3518375130d16962d28d948a63243438d405f80be14c403046ef8dfe109c3a4466d8dde44648bb87110e661b9c28082f50cda11ba2d2c00b1aed162e2c580890e0501d62098074891f17e42d2446d895e11b4247445b8bf2107c2d2408188b60202335c4ab11da0ed4385866b10912506133826905ea0a4c460480f853a203a480c901019e187443842bf8e320afc16e48ff85fa472244bc5fd112d039e2fd80e6909b066415781869047078c0e2469193f207b21adc5f7061f08048ea9141224a0bde17a8a28845308a4132c2f71af108a600380031ac507be6e880031ded00a601481ef06fe27bc10a811f069623140c0c18102dd084e0018dd080530dfc4f7802906ce261c1ad859f109a1704411402983de12541bf8229042600a40108690805300a41bf81ef04521714109824706420c3c19182f50e0a099401087d511fe38bc0038dee91ff008485a81fd0042056447f88550e82263483348ff82b218f421090ac84cb07bc190837f045217142e0821305ea07f41328e871d0a39fc4a08e8284cb22648a0907120da099483741ef86fe07bc1348287051209ac15d839f06b50996834842100a107be1bf89ef042a047c1438268828723fc70640439c26001c779402986fe27bc121811f06b207bc0f680430052099415d81430dd60d6a114c30f0642047c11489ef855227ba1cfc5c5073d113e2fa844f04f928c62d791dc84fb17d413e478d8996154a0c5c9eb0316150a09dc5bf0cc5026e04d878d02750dbe1a4836e9387076c1a1811e904f13dc4e147bb84ee1eec413471787e60fdc41285550c8a0d1438b86e30a6528be1908a2784d2289c13540df81be01823c8c8170f2220c2122c47b08f2144c25e81208103) (ReplayFast.packedGroup 6 0x80a175ca25058a149c182842906a6157437582eb0dc9200e00489089003457c0ae47c38bea1ae23dcc5f5083a12a43c4d16b239a200211dc4790f1211ea106c2bb04ce09ac35082ed062a083411d878a8f4f12b445b4789893e1404246473f8f1212a239cc41f0eba1c7e3e2916a8e17025c401467d88f219f40dc4347a24a450c388817b02f20a4c0fe84b7068e193237bc41d091d15fe2bf84328daf1f1432f46b9883a1d1a350c70b04d51a2e2f183510f7e047a342c0ad057a1c2a340c6ad0cdd119e2e982bd08ce27d20e8c1d10d0a287230dc61b08b204a4372446d899a11b2324c4cd096d03f620e82010bf245048b586d701f90dae1b591408c8b39240078d9086af0d5c2ca44b3895a0a7425941f789560f140fb871c8c47109c10484a488db11f423c8495057a27cc25b846c8c331d2c43145dfa246107442345d9a27e470c5084491878a17648ea424589220912225c20908950a061c391cd23aa14341d8912508260a022e7c5ef2311161e2f882de89ef1c440dc84f70865158e18f80ac8ab7173c2ad90fd083e43da2adc427084243d22aac2ff0e71144e3dc8d6a879f0f3c08844f5853a13d227ec9b5228113ee2c4833c89eb47040bd44c1853e258223bc3c5236a0252237ca531de503a627980e888db161c43144338d42255435542038406188a122c2450a3a11ea101c5bd0405100e180825c87df13d4277847887b709dc3e143d187e60fd4217843e879b15542ad84768293022c00b89e502910f1e23086f6869f158c1a743c18412463a1d3c45d07a108ae1158a26873304843408244860b16742d0859f0af6160c1cc83ee84572a2c185831504560c121d1c9ff023d0d5e43785bb13490d4e3f683a70f4d0bae201835285cb0a9c2db408f8606023c30c899a81d70b9417580ea86a7132c1d342f98a7a0d4a178c2f1108109261e3914d2245084e37f842711a9062e24282770e7d052e8e18a148063007c018840308d2084c21983f713d21edc2d0857f077e0f6c326864510ea177c12440318e3e100c1098433003600841fb83f3002a1404292851b0062052c1ab841108ba0efc24f8471102244643198aaf06fa0be4000818a85f3381c17c8e1086af00c400a85c514d1052e0188015028337fc0008d8a8063084c201871f08660fdc29283f30a020054010887500623dbc7b38f510bda178c0a583cd02820efa0a5cf4507e22094324403188660e8c430866710ea084c201871f07ee14941f980150042006c018833b08da052c26083bf078213ec43a866706761c641fb850107e611a427e846f0a2640bc1ab89ea8a2721d41fb85010a2608cc0018dd90b8e213c6cc45139e063b8c77d85ed06fa2614777435782d2178c1ab868b112a047a27ec809223244942a8818b10a2000c1408ef88063100c21983a310c213f443a83f707e614942808015004211a4109801b079a1ae41df8513093e046423891190062062e6ee8dd50bda4622018c88b006217042df818a911721444049125229221260018f008c9325f4324471f8806084c219801b00420fdc00a85011092213c3cd878f0b8e1c7c0018ddd1bb217ec064471f9e0635e477c8ed50bf61c7a424c015109e17043c7479b949638b23a7cd8b00063a8a381ce2300124002299c0cb1f490fc67a28d8b03223d921edc40308d2084c21983bf002a0fc41fb83f30aaa14cc20885bd07b50d26135834904cd1ae6219852507460f344e1469d8d3a44142fd90848d3b17b42f8908885f30a7412f82f5038e072438182f888db084c219851308be11b22ecd1250aa20a0604a82810bb10f6e2cf857b07b60efa289c213086619243228aad136110fe28e89e6880710fc201843310ea385c00a80011ba1101e203869c88071ae421983f707e614742898403024212ec23c46b9886621841fb83f30d02147434ec403024110fe21f843307e6084c219869d077e11741fb851d079a25cc122846d88da0cea34ec2130866132c26284bb07ee212422f831a8a33229428c830305fe3e9228cd1af1f3d11b64d8835d0c920e3c412443f802a07ba065c2ff0195084e2198015087e11b4109801515651356003870888db10cc10980151df610fe43a8228842710cc1fb85190a46007c0db83f3087e048400a85ff09aa1a741098a6703de12bc236421388660fcc1fb85190a46007c0db843f024217fc34e84d5002a084c533469d86e61c4426086b90d41084e10984d5002a007c236c0031b15084e34684d50bfe10cc1fb8523003e06dc1f9843f0a020054010846d0b7e0cec3828345042611c43a78809145e072426e81fd0d3a1e6c51c903288db135421983f7036e140446b801b002a008452c81ef054e11c44048ed3134a37646c78d6d090a11b23cdc2a70f361d4a3a7c4711012446426e91890d3a17c4153902e89ab17fc21983f70a460fcc0db8015003e00843a783bf079a0dcc7518ef71e02135425786688e9f10cc1fb85190a46007c0db83f3087e0484280802111ae006c24f84c11daa3a8c77b8e2d1d623c042388131054e1d3a3cdc79b0d3919a676a8ea31af23be47808eff032219a226ac5c7111510fe2d7845f08ba10fc26a83be9567000c6ea43ef824210442bd83ee94d32acc0048a6895672a447004ab1a0c639c40ff90328bb306442ec4aaf9c1a00046dd4aad886615fc1fb4aab83fe)))) (q (q (ReplayFast.packedGroup 6 0x75c3aa849f03fa37d47808efd12960e22340c00b03fe17f44078ea28cef007c77945b78b32107c00882351d45166600a8ef285471084151412d917a28bc09688bc8b0f12d415381d6827b12d41538900825b2104096803300163bd4771813d00b614048e6894d08f915f62fe91d685cf2a8c134412d8fba04b41674235826223820eec6b712f6243c35141618dc2475a096c033025a144209ec41f03fe0582096c00b001204b44a7841f0a0e07748d591ad093e04f47718efd1e0206e425b82e71bea079c1c480af129504f60ff88fe825b00242be8a2f2126384420f850703ba46b484d909f0b0e04f43f98235213246ac0f5849f0259161e84985bd234a42622bec1710afa424c8318ab1083e141c0b0c1bb02ba05843f9912507c915f6005894f083e141c2b78ee28af3107c112456f9002016a288c4c30d9d13d6002800b1b0d130e002800b08cb00546bc4459815e252c08f444f8e22246421ac6e70aae0f22202c005002a37121a9c00b00663bd2198c00b1dd507762838a19041210842fa87f322be113c224859882ab0a4c0be81fd10f2193422c8677087a15f4399413da136425c0c68346826f1a040dc413381461f52096c1650711043614f813680b717f43d54033836e00ca01cc3c5141100ce01981331fe900ce48886d911ae256c29684130066016c08688ab010a005c01c8fd31fc23fec2db8f32821b016c1d5803312221b644ad84050812235c209852d12ca05c406881dd1fa6394c7f081ff097204447ff8f330022366423b8ff7098616fc044c4430b121fb202dc54b0067244436c895b11ae104c296896502aa0cc401988ab002e00e444c874712a500e619286310162022402d810c8067235c209896507ba1b140b880d103ba0d4c0968435006612b414e8225105a04440eb856f0a7a07fc09e80390a2110d67ac8ab1213221144668578825b3d4483184ad053a13d4096887686a705c40ee8965002229140028d6d06a63752198c9110db2259446b83311156021421a8017216a42cc8488f5f0bd60a748ea8617224a22ec833433192221b644b2817101a21bcc0ee83310d9e00c44a38899117a47541b291250e8205f414e8586866305c448886d903ba1bcc068896520ce39ac8318031066222644f841dd8a5a235c192863108ca07743768643045d1bce008801f0f0d0c264ad830900b602c2372c29303991b660aa88e28d973e9c0188fb08cd712b414e88770a0618748e191cd1105193e14e83d680b3005c02c462d853e19aa2dbc2010221021629688d7064602121acc4270e922092088c29d095a0f5a068c52d11ae034408841b192b618c40d880b086633d44379907082230c8c08885890dd9044614a83230db20442068c52d052a0c8c068811083630d643da415588d204cc0d881550a960cc40078f33053a12b46cc8877006e187431988091265152e3c780151fe10cc6234801703610af61a28646836306c40aa813310c6394c15e82fd0fbe152c7ff82930b6e3fec0e6c4b70d9613c410883f50812073215ec1331ca60af409986e51ffe18b47e98f331ff60c1433385e3002236642618ff70662198c209887903fa11da261c5bf098518b67e983050c5a3fe215ec2bd1fa516de0ff91a2857b0b9455341b182aa04cc7298ff100623fec104801f1e6604c4379879d002a15dc3fc415582663f840998ff502aa0af42db81330c9e005c79987311ff606c42cb8ff90a0217c44ab4731895a223417b464f945e3f4a2dbc155001e29a2250c4a905cb46648e684ab0c9d0af60aa813300363fc20aac1331ca604cc7f085b7094204cc7fa8a2f02663f4c3f481550e620af425582e51e651cc60998011057a1cc48e18aab1b311fa60998ff682ab07fc09986c5084e055439d84771e6618f60088d988bb3104c42345b78266394c2e581331fc228bc7e9888b10d112860998ff1026600543c74451a27617641b242bd9ffe114414982bd1e6612b42db44519ff63ffc33f82668797247c701415583fe109c2fb82f7239a15dc42583b5076201dc03c84a1005611441e587e923a6055431e814b10a9222e2f88a8f142e0d9243ec1911085218e0998902904b17dc3d5c79d0f562842099c133036e0b3a39dc1ff05ee109c31ac57711b1176e31a85da8c5b109c10486ef0bd644ec24f8617106a2212252c00f1af104ce3168133094904b6319812c894b12940058a2f1ddd04ce099873a8fbf1cc431987de82670a742568877238604ca3bec13513c202aa311c1ff0be24502019c58700663d9a2c3cf670b0e38ea252c4a5001e213a252c9050c5a209439d800b095a1df47808e2d1dc63be40ff818d094a188c2098efd108f21d432b473b80161cea412c00b0b9638b477183531279130e30584c304211df639891c300161cec1538e2d0e8a3b8a39dc84f077300447514373877210e41b942f78f561e7410082f722391b96256813110f9092e213824a8b0b16143f6462d8d9e006c36786e5108e210431683050e7600c43be8209000a002c6c0818d23ae17ac6c1462d90821b9442383050d9e16fc00f8a2f001600144128dd91b8a37543168d8a90a328dc0e24847908200245484841802a1b3a412c0311b091b9636780050062006c00a8dbb1bae35b42fb88430dc3058416f458783fe15e21a9c1cf0b0d0c162c7840b10ea1e7c46181eb0dc2) (ReplayFast.packedGroup 6 0x3d4a07bc5f305fe03da090c13902410c6e102833885a70a7c02a42a38be60a7425884eb0602185c721422d899610a421684790a3a0fcc1df8861018906ee2f987d682b70a9c02a408f9e6e011c7a4407390c6000c0038d6480b716a439a853508f5009e54b801502b621943cd85c7004e008442b805b099627e421485b30a021a2c209856f075d016e0ad80150f360f7443285c7003e008402d87890bf2023c1d7837d0b82070c24f8072811f00540ad879b07ba21942e3801f004e1d3c010805b0f1217e442b85c503fe023c244818f045a11f423c83cd0b66140439a8135082604140dd856503960e3c41b422d893e12ec26283bd02420c6c039c8570e9e19a40018ddb1bb20a8c6e9405b90ae21942e2874f0cb228bc5528489075e159409885fd03fe0bd48e587a52372449403987570809009e00a886507ba0d4c00a883f02b6219400f874f0f36008442b80270f12016c0f1822d0912126c16989df05060ddc166422d8262142c116405b802a009c3c4802107ba056c43285c7003e1d3c3cd83af128e023c244818f00b611f423c85210e6a11042d9405b875e1e242fc88650b8e127c24e847b0a02170442b88650b8e19a43fd800304fa375a013c021002a056c5178857075e251c0ad801f0e9e1e6c32c84890262016c2bb87b500e6009c6eb46199d16399c74182a70d790a8e15386c6838711f430c847882b700543f4801503861ddc00f815b0e9e21943cd848908da008442b82a3107d218e6fc80011b09216e0038efc9083299476a4777802a1dda411ca3d1fa5203e84f8fa5213640cc15389ac8fb728e409889a88e5f0764397847c8f473f040048e068eef070c3cd87e9003e008411488650e9e1ddc2f785fd10811dde3a78a3910ae08a443287a309121ddc3ed83ae8f471d3c11488650106203c3fc42979b8a009c3d19033052e07f44118ab0852f0a5c3a948558bde17f48374841908228e42e2896f20dd21062e29040901f25844208dba8fb707fc40747778fb60e82202c0271bb5070e00a879b10ca10143c481c30fd112262448d8e8387007c3a781c300420ebc0658856875f15346dd41c3885208a426583dd0b8a078c1e6806500c204140e183af01021dda202c01f080921266d680011c0d21164638fe084f709ec8004405802a1012412cded000e38b2202c4050f35144e2898005000638a2202c0150e9e005420287e99b8a000c77747a38f463712202c0150fd210144128801053a21146f585c51bce17bc8cb896105ea0e846e14845a1e6171487385ef09822102412c7e9080a032c41285f9108a376c2fc919705ea0e846dd484580063c04420c29d0b82465c2b382f503220e8483648258fd2032c2fc8825130a36ea412c001130a3832404c0150f1120066ee80011c451fa600a87e88ff321246ed47e98fd200846d647e98006008476a4405880a1f764a98f32811f142c04744058fd21f742028fe08fbb1f743fc900101963f4a3fcc7af147a032c26090f28fbb1fe480087dd1ffd1fe614e800b120a3c04086875f127e3bea3f4c0210e511f7e5238ffe8fbb043454c446d8b8211b21a9c5c706a51f1e2f785f921cd1ed621089708cfb17f4228446d899619f423647af8bfa17e483b479385ea44c23c6c5ef0bf2409a22ec2090b450f361e6840d08ba11541df47899bba000c781478793c6047a35ece8b0d8e3a221aac355090d196624385c506a916ce23c88610aa515ce42d84f7831e1272236c4f708f10d5635e852b06460d54375420b8416081424f87af0b65042e2ce810a873b0e5c4bc4107872e0e72068c10708d9021604280d0808f057c02342bf871a0afa18dc659063513961398ed484f700146ee420b884209ec3b3820a8217145c085847a84f717f42ca827b09c909c66e980031df109be7fd820b1ffd042e2af810a831f16740928517021500d614f88ad22f21b1c34c856704e209bc1b18573031e00d23aac0471fe91d262f790e08e63003c6c046f9864a238a379c50711c51b9e2fa85ef1bc91b863c9811e8db309b43594511883a08041eb4047909e003c02342f78bfa10743c482f683bb37842f58dde825b003c6e240d3895612b47b640478fba002c01986d901a6002c019812d11c62414771863103fa002c77c86e1008d034e28880050016034c019812d11c6077437381ff1dea3bdc6bc841f1072004424f864f1d451b9e0058ee301063bda0eec00b0066077436cc1610bfa3bd20eec0d30a22002c0048033025a238c36c8df502e23bd47808ee3083e0c9431880b111de07f40ee86811dfa140445946d9801600cc77a86d91dc51b8677a8ee30bde23bc77d46d98c62107c0fe84b882c307fc0b0457d825e272a041c3250a56020c41c40d3917a1f74019812d11c6002c069818d0dc207fc2be8ef48cbf12b432f40d3806604b447186e70db20a5414980d28dcf04b447186e187c228f236cc29505260f840058f0b0b7a41a40ff8f0d0be2073c3a141dd8e220774367c71112b2113a340c3250c621f1c0584097812e2a82069c5fd12c1020e0698082890f14ac24386b3052a0c8c37582e105221be41aa412d801638b4096884e8b6f473438e45998bfa06fa1a9c4cb08521e3423c85af13da21820ebc711146a21e2086d1c30c660432096c00b00120d4c09685b70b32107c00886811dc63a8c098829d0546)) (q (ReplayFast.packedGroup 6 0x26640368477140a07f4035842f038a04ac450406d83220f14034841300e201b41f982d3078e2282140c28113363cf40278f4285033e4c4cd8f40827b04c409e4263878a0a0425440b99fe602567fb82631f8202e404a9009006640ac7c887d90022270479f40959fe2098c7e080b9012a0d4c019838110fa36aa1c0d13b108644fc0c8868f1b1902567e08263017202541a9c00f06f23e147298509084e00441a943798066400204acfd3012a12a48e68357082621d453440959ff212a48e6835708260fcc1fc836523860ffc0e581c503fa02546cc435787620f146cc430f86ca470c28989d51b31098e7e080b91fc2098c187837d1fb50c3e187901c86730a4c3c9826a84c73fec131833906fa3f5219cc87d1b36003c2288e5484c70df4131800f1fa636641e288af0f3a47344098335802e3cca131c339094e1ecc121822f066a0a2c1314353844a3cca19cc35b1fa50b4e1e288d281733f0405c82d31fca404c1ad837d1fad0b4e05c8177881e3fd205ccff31fe23fd47e080b91fc1024e72f8e5d1ca21bc45138a2322760bd42808092817302e47fd817700660b4c008831b9f0a3ccc729873b084e08247e982eb944e288c17a850123750b4e0118d6b1b56283421382090b4636a20bbc033004a06ac0768023141a0cf40bb901d2042396c80f82a3884e11720bbc3c50322284c0bb9029035247520bbc177084e082423b41779cc61c1c73040b9801e02e40bb8da08173003c3ec800f1b3206441e2800f14d20d6c8eb80b91fa607f44618ff8852f133424a847c850b0f14109408d811a01820fcc1f91c2908b637d825c83f3001c77a41e59fba011c84641d9800e382a0ddc98310ce3d2a0cac0470e5105a67a280471e65051e6f085f31bc504562fa8748822743743e98dda804f006c01340fb850a099a078c2a706ad032e153897e80b7228c4d1404d8b8a3f02013c1f9004e00542444027809a009c0188015107d013602680150f3501361e6804d0042009c018805b144e288c00a81050452078c42890a480b7016c00a87890be60c6c1d74075802608a2026c01f009a08b4013404d80ea0134013803103f2392c03a804d03f2391471a80211c82016c1518e4c80eb0134010802700620f3403a8e751cf239943e8805b1cf6032c2e08e7281971c1c2f986990b8e39da03ac04d00ea009c0188e8680eb01340108075060217cc0658e3f232e38da065c30101e206ec1518e6880eb013402d8e8c80e71c1c29d404d803e008401380cb045a00c41e6804d2086426c875898b002a25bc039404d809a009c1168075081e3ed203ac075004203ec7a282d31eb103ee03a87070be6009c065822d00420b2c02680fb20663e94104875311fa1e64209878081f71c1c013822d079a28e40ad85c5004e08b402d8031079a3e6c820819511fa05a42e384fb15ea1bc48224075809a009c02d840f1f6d0136013822d003e0084065805b004e00c41e6811321da410c7b4909b21d60a9c553896f02620c048c985770bce38740fe80fb150a013403a411380420b2c065805b004e0f3408a8113213e3d640988015052d044e1808147208e044c7b64147860217cc383814707823d120a3c30101e200c40988a3908ea14041fb843109f6051c4df4115a09243cc7b790a1054e25bc47b4051822a168c86e805121c9045686f805121cd032e013803100b6032c0ec801f0229076607880210196016c0138031128e146400f84fd1ea104560fc8f2d1e463ca407b8f208197016c0fc802101963e6c7cf85331f6d032e05f81f90196132c0ec80270062016c0108131007a04544a38519135507661cd8c8b06f21aaa065c05b0042076483a9047213e032c87941d98042009c01881f900b60eac4a380bf059600f408a81e50a320e040ec8a7b14da1a5453b41f9881e009a02dc40500b5079601e89470d1a203c3ed8f9b1f3e26bc365405b804e00c41e684690b8a0baa013c0271cfe0f342e0805a823b1cdc6e7405b804e0f340af811d00b6431c2e284cb0852140423c847f219243040fc8a6a823b009c02d83cd023a11b4863411d804e016c86383530799016e22083cd004e1a342d481e5003e171419c85c7023a0df40e184c500b62a7c1de833a823b04741b2838502960a9c7a94385823a25848344339804e16a41e681e50b8a007c220868d02e228bc552856505ea0e147b8862306710e1601381e508820a9c0b8868d003e0f342e28aa50aca0bd4517815f0936230483441e5804e079425d838508820a7c1e685c7004e432486285c5218217b44b48ef483cb0e1422083cd004e0efc15390932192043449c836503ca10b62f690c0877f009c2208385079a171c1df85c502390efe153836512c218cc83290810e023b9a1c2c5a9004e0efc22081710d1a007c1658027079a171c0af82a70b66020c7d4872f02621a3485f8a6b085a1abc24f89bd070a11e22d9c027079a16a42e386c50c4a11040af849b054e25848328cdd20f600d484045a9879a16a42208027217e430c86482090b1a171486045a98882009c2d4801f1ec2430c4c08a2f20d116a622083cd004e424c86189a7238617143e490c08977007c7ad449ba0d217c44a444418042009c81d442da12642fc86282a1120110162e383cc808317ec02043cd802a219219ec73d0f620cf21dfc031003e3d8219cc031003e) (q (ReplayFast.packedGroup 6 0x77c7f98fe1200217cc01787391ca500be20e85f3001e3664534801700323ccc7e0829d0ebe3fe444f8567239a00bc1d841df9fc240042f981df1ca6103c5118f850a020c040fa8ff9044b170c0d5891083eb109c0278ffd0b7e3fdc37f824b239a3f04009835683bf005c00780191e66261439141b1801e2112086c52911fa13441688442819716fc03540bf8b1e07ac20588c3146e018a05bc3f507ee13441b08442812b0a4c15882c11272077c08f40719ff601c401e8ff51fc202547f985f5017e394c05b89bb079640041f08f84816f02fc7298ff3083a3ccc51780b7200102fe7f98a2f200226ec19a409580e23f847fa803d145e400404a8f33095a17cc01e8fe106fa1f2c7c24095807a01c47f08a2f200217cc1ee8ff50756005c7298427003a3f0404a82090b96101c1be80ad0b7e3e1417a886906663ff2059c04f1ff901ce25a80ca80e301c403980bf01663fd40868ff30bea10e2086ce53084e12b41da87e322ee2cb48d58501007a0eac1fb84d10886160c2c4875d200206c43558f85052624c2059c073007a3fd425680b31fe610742fa89bb0b2640047c28631003207f40888fc0816712b443b8019238618cc7e0829d0c5d01ce03880731fea3ccc7f9841d002e394c086900103ea238c0598a1883eb00f4058863104860074340822f0a020dfc16089d32355043620e8ff5016f141413e80b38fe6450c89283b1003a3f04464802f0c7901ce039803303ea3cca039c03d00e23ccc80080170022394c2f9801d1f820c3c7fb85bd0412109c7fc91d50dde185c224849f110901c601e8073016e01c40599019201e17d438540b381661f0c80a40b3895a1b1415080b3083a108c20b820b193e327400780191b3a3f1408680370fce204443887bd10260e041db84710d3620c4273860901f20be2059c22511c21e4407c82f50166238a105c41d084e395a059c2250afa2382038c07120364064807841d144101c61d580bf07760954256820b054202cc1658071132614dc56e4071817e0954165820b095a01c480b8fcf083a08942c389cd0f2101c615083ab017e0eec383807115ca0bd4297420ba05a26ec80a40b384160064059420b884e28843e19016816f01cc01e80b7006606c410584ad10ee18747ff8fc11f0a29c400c88f0841740647e38f8b003239642138234816f01cc7fa84051ffe400423182e510dd01ce01e80731fea10147ff8f3304163fcc20e85f5058e3e14192863103fa241c7e080b71ca6125c11e85de841700cc0fac01d1f8106c618481b080e740047ff8ff5137201cc7f940b3877a395a039c2e508a501c625a8072807b00f47fd4053829615bc3f386d6807b208c038831b08ba00f40598053083a121c47182f71e663f0472982051126236417a820704d61f8415d85591ffd014e038831b016611743ff82050bee3f84029847d093e233c0fa85de8167117418d85f700e202cc105839b0e720f1a105c0130f1d02ce22e803d0636394c20e82050bee3ccc7f0900105fe08c201ec31b00e200f417b801d0e5100f6038831b08ba02fc01e86c5083a17dc2348fe11ca60814029847d093e233c24682492246177c1b182fd0a7e1f8401f88b480a714042958a8705fa238a01ec3ab06360f7422e8053083a17dc038801d007a09bc068823b067a0e6c1ff820504162a540598fcc87373f3c1cd87c5077d0ffe73084291c9d09be20e8fe12002394c17f826f07fe2a1a22ec31b00e2005c007845d05ee0064391445d8032117479988450e460a744ba85111076238a22ecf331fc240042588fc08853107410083bf0f8a1e0a177c47b05de11f21acc5b507690c6e0388ff308523ccc22e8865001e394c0098fc106360d6429487c088bb3f842fb81b7200212c417f8fc10032394c40a84270463233c3b780c7046101c67fd8ff50852219422e80711fa50e6e1cd8fce80e33ccc25680131f820d64038445d9fa610a42188f331fc23f04256829d09621444800844180663fca21cc6b91e6510c60098864885300444324407880a1e0c7ff44059fea12ac7ff43ff8a020f021e5c4ad125d03c625a80f0878f393c07e8e628783133423e43bf883a05743f991250f5a1d9c45d40b39282151c0598a92877b26e4731439b86b2398a015c02b07610e1641c8ece805700ac03b4381895618dc1da419d84ee12140ce437985fa3e5a1a9c00f1b550cbe242832e8667142402742d38d0a174c05686bb0d6e14e20fbc427109507c6213896a80d701ac7f94177832207da035c72900d605dc7f041ab83561e7a0bbc03320020ccc1698ebf0bda17240bb854306a6289c17a81ab0e1207c41e5435386fa24a2169c03305a64004199c5ed0b863fe2169c379017205dc5138a230666240c101c8751186102c0f58202848b101c1e841778bf63f4a05cc5ed1ff101ae7f880b91fe63f84394806b02ee3fdc72984390922003c6cc4177895205dc17287de82ef0d940a58823144e05dc2e48911035721d420588c30b1e07ac199820282ef03ec3458910825712a48cc84ad0c821d1a07dc2ad01f501ae0358fe080db199c5118245087d01ae7fb8fc102ee01ac7fa80711f0a01b45118501144e0bd425485e7133603b60088f3280e3003c729406b82ee06ac7fa806b0a2610e42488d9880d701a406a806b00db11447e9406b80d203b46cc83c50322) (ReplayFast.packedGroup 6 0x23e2188729011e031c80085551fa5031e01f8ff508623f04063808f0cd603b443240c7807e031a05cc747053a21fc067408f875600fc218808f017204c41ee806b1fc216f42028365092a3f4a05ccfc720363f642fd80b8811f00fc0478ff51ffa3f841be8a2705ea40047fc846d009d031e0988ff4811f0eac218808f086200fc0638131a002116c7f940c787563f9c1be808f201e267c4c980bd883e45aa047c3dd011d02e67f384511fb102ce3578671017a19ba02ac43707ed00fe0138ff10862015401f809980661ca201fc055005e00fc013843101321c447e08fd31fe6107c0598fe1067a17bc7fc8621033628c430d849f099a21e405c8168816708f43888431141a287419081d102d20ab41738131016502e60fe864e81671c442de83ff0335026601f8431018e02647e08fff1fa63fcc14f85ef14e63fe204cc055007e3f4c5178fe080ab026402a80b92001015604c8055007e10c47e090011fa63fe4063840f1f0a288c28080b30602092427584cd1e6502ce1ee80271fc201ac51385bf05ea02ca063c33d1fe5026601f85c3018e40047e985f90131031e2e1803f1fa60cf404ccff30356240a02ac03f00aa40047e985ed0bf23fe40638ff280ab00fc02280551fa63f847ff9001053e02647fc84cf067a3e142078ff2818f0bdc4814099853e29ca02ac431004e095402a809900d6172c80085ed10d102662fc9000811f16f4035405584aa10c401f8027067a01ac2e58fd30b7e44ec40290011fe621a47fe8a23144e1bc404c404588621ca201fc02700aa04342188045007e031c1228297011e0a340ff814f1fca450417a82fd123214ac471414f807e0114122814e851b0cf47e242458a4e289418d86830e65023e218803f018e283401f8711008a0b9c17a865904aa009c7e08053006601ac14b808f11c616fc3d5831b0bce2a0a07cc1310b21031e0d98431008a101406380f91f8207fc1228041202e103c7cb8977228109167f78fe5081e0daa07cc4310366011424d40c7894e3f040ff8fe100824002022c03f004e11a40228fc303fe031c806819b0c4200cc2668413200611d42fe80f914823f8a07cc0270066400c2fe81ff0cb21eac31a8f86818f07fc2fd8041018d011601f85bd004e01140cd87110c42127c26684bd0826186c1da86470fc207f489f80f900d63f0401983d7053a023a07cc5fd12a2246c2cc4045807e16f40d980271f8207fc1c0806b0082405c2078f9712ee1ba48c98f43052613340c9872d104e091201fc027007e3f0c8058045200e17c407c4045804e00fc7e1900b008a403401990030bfa03e626080c788a23f8a022c0271f8601142fd8fe30b7a052c54c806a807f123401f80c71f8200cc14b828d01f23f92146c033029f0a5c19e40c7807e12347e080c71fda3fa422b82a71e62004442240c783661014063403f807e16f47e08033029e17f47f9414f9f8200cc013833d00d603e62609014807f16f401f85fb200100fe01f802700d63f04063c1ff09820104816403f891a17f420f84690e7e0cfc89d8365095245ac2b4853f040e44fc8e191cd19663f0422684e103fe475c16f91cb02fa01e416a8237066e0d7c0a780f9018e0a3401f8cab008a323a246c1b3092212342de84970be2100c0198fc8894f014c7e0448d84aa009c24640538bfa107c02944918366124424dc405092f0d9424ac14b1f81124612a80270b7a123603585fd04aa009c19e806a890f12a425a85b688eb3ce40138f3488db3e14284900088c717e43d3445d896a2542126c479049a1a9a229c5f90a16254221cc5fd1c490a0631d8281210d10a621485fb0be23dea214cf570bda3d52106c2bb151a287410644238b02053218dc711063611ea20bc0971ffd1056331841488070a5c2018fd6880f1e3480b85ed202110164658fdf0bda3f72201c2970bde3f721ffc49f11220b721e5c5f906790f1e2f7833c878346b43ef43bd812e1f7a1dbc013109d0e6e1cd85fb0be2439a1cdd06f0bda41da108c21107ea0fdc21b8390870317f419e437f883e1a921b1c855186a41a21b0c93721810d6645f85f10bf63eea1abc5f10bf6442a19ec41f0e3e1cfa199c3c5217d0c6e399855d0fd90c3e2138358834f0f0423e84f708f504d63be81a7026909d613a840285f3107c3f742f78b8606aa175c5f30bea378a172c5ed0bd637a2168c57310710b1e13b86b4801300246b242c184623b2a158cdd50bd6375a11ec08311c5046e08d823c8547027c3ea41dd8dce077214bc5fd0ea10a062f8910284df1c3477485f71e29097e004800b1bf9055e8af815684970f143954249a31245dc180825f0c221faa11ec9972116265c2f6908e847705d423d423580221f72118c62500e1077e15384af03be242a105c01b00a9077e3f88594821b009c7f84093804e0432038c3cd00ab3fc4017cffb00e21ee4017803d145e07d40178255075610c403582310126405c1058e7f1f8a3cdc10485bd2022227c2bb805512761d72049c5cb03ea01c4017803d0366288c513837d0a020bd411a85f30b7e16f40ef823b0126109c104828105d6179c44f88ea84773f2c0278fc8846b398c7a18fcf1f2e109c10491ba84630044038802f20020a5c0fa84310a261c8c151889c83eb003c43241df9f1e013c3cb402f9ff601c401781b70f723fca017c071007a))))) (q (q (q (ReplayFast.packedGroup 6 0x41408f80a300b90e3615b845681231714048436b83da047c051806682f738f425a8e9c81a33a7474d86c71d2d0246048808b001e06cc2e3802706c6170406884511cf903460d9836302e2114474580111c7612d41b540918b8a27e406888590116003c01385c101222084249880d0246047c0f6816b01460124033817587de0e9a048c1b306c611440d983631d1a39fc7428e4722760c0c285809104f1052e4a391408117022c32c85c503660d8c0a5801705c5052e01381030b8e022c410817503660d8c09181710296159404f83450a2a147c1b685af081a05ec1c682a300ca0a0c0e58267029f0a4c0a7438d823a014c3cd417b8b5e170409189d90675052e0d98363011620840ba85c10b8e05c44fc81ed054605ec0a5849f08fa04742808053077e3a1a0bdc44f146605ec130816e82eb17140ba423b8006373a0bacaa50115053e1c687428117170404541259baa37640278ddc8247152411d410394be3bca050c09f004e1a1c0e1409f88f61d2c0a7408b8b8e11cc2e2899102060284092851702ea27e40f683ad0526027c760846100ba048c3b0808a813f01940308123013e047a1d6c26b06920414370417588e6040c05081250a2e14842e28991002e171c0b8856505ea04141b685af02e90e36100883e86db009c3b941759d8204e68b98064814311cc2e3838b02060c5c134816d06da17141358377011602841bd807f06760a4c4c891d5224a22ec41f4103802e171c01381c302060494343857b13f214d40f6877e824b005c2e3847b13fa1d2c09c855f029e1a4403241038386009c1c681030d0e0adc23584bd0759040e1c6847b0e9613b423a814e811704940308175081a11ec22a810301150a8e0f682a3023d11d615b846b075b0eb435044738b8a2644171c4510f35052e01382e30fce052c3cd42e3876a156c38e8d6d05c6373a0bac73502ea0174521806082eb070c0ba849d0272019a236c2b7098e054a235c2b70e320b7222bc31704d511060a182290b8a23e42f883652386003c4128745053a10e600888fa886b10e40038434865f17b4486832e887b3db47b58a0f1d4510e62fd85fd1e1d10d62fd8438872f0e5c1a588dc885b0cf4735442b8f5e29bc83444298b8a10a2210c5c52219105e136816d085510168509099009e42721ffc7c707f50ff645190e10be6439a1fdc42d21910f8671185ed1c350b8e20f8421216907ce0f183510b8205bc0b281c504ce0b8c40681f287af05b451d43d587ee0fd426888f30b3a110a1e1c59f0af615fa1e0c8330f6d0ef61de8f6f11be3a321dec555037a0a7471d439f8b8a0e6a1b5c6191c750d7e0008dd8867f104c32b4337a0ce37348e5800f1cf907a638a81e8864322ec83542fb8ca208042d59131108618e40e582f503121c143f2816e82bb39c484c82fb212e37142f5815c81871b9406142fba12600c484d42f7a0d2052c73f42efa0ea17c487242d585de0b52173d0912126005c17342efa122424c00882e782563d6216ac171156237143609096851b418c2f89098844f0d948e18171044e475a128cdbb20da29e47a8422787aa0fc20d7c1c10d9d05fe0bf8a3282f706bc113825110f1030e0bd80c30f2a127c28685da84b721e40eb88f4849b419c2f890b2848b034c238423da0e241ac83786551ea1082638881d70c9a28c421e8583086505ce0c481fd02e621e40eb825b11ea1bd20f4c4350dd9045608a836083a308044d9408f853a023a0ddc59d0a461c4c3f6408f8a0612b4047419b87fa09e20b4c00f00b1059e057864a82bb0824360415584aa06ea0a9c24d04cd053e01382ee826f13d444e41318b8210c2088c5c7073d00fe01f87fe8197288c51385011415031e44f915f0de217ec36e918102ba1b6c17d83fb0836054a05cc4850c4d0256388861f0d9d01161918218807f152c01f8ff508621ca402280950172031c065841f077a17bc7ff84ab154246b43f185010a0e21b447185c302ce3fa2065c0cb082e0f7409b40cb883e0f0428388e30c6207f425c8ffe818f011404a80b907ba00bc06381110262032c09bc5c3080504c628085071232238c1918fe08223031c04a80b902d200bc02280cb0a02246417a873f0c5645e2063c045012a031c05c40cb8e22107c1ee83ab07d625443f9849f224a06e425b897b02a9031e01781370b8646947fc40b987ba04c204ac441008a0eac21880c70196170c20284a90b760d948e180b90129031e02283ab0862032c0638ff281db0a4c28140c78cd6025611a8864811f46643294045807e10c404780450eaa3f1a022c04501da02540638fe10cfa3f4a063c0ed083e053c04a80ed011e00cc06385bd022105a62fe882282231a3420f802f192e324c7fe8fd31fee07fc2fe8897078604448b5873f08e6033a063c41f005e100c8b5873f08d6033c7fe409581da02540cd85ff018e05a20cdcfe11ff20df437991a4818f03b404a80c682d303b4047809502d23fe47f68689150105a60178711026e15e40b485bd1fc20c8410c4169805e1c447f084671e650256076841f012a053e7fe862d1ffd0256076841f011e00bc21881370af246ac24f84b70526107c281915f07d617bc0b48ff903d2025209bc5010a0e1be448c40ed8882023a067d1890d5215b4336849f026d031e04784ab15421f8c88c866111c60f847f587791d79) (ReplayFast.packedGroup 6 0x46c0e0892102a60ff4057828311b5054e47d812b0085046e0d480b9009e0df400781c3033600443df8a27002a071408d815303b624820e1c37d03c60d441d081f30faa071414180a31189066e50083ff03864584307877b11ee249c0648ef5033637d20edc3fd095246641ea8501048a010a0e1ce17217a464486641a9817203c411441538b82071454e81db07261c5a08dc1c5023605b44fb411b93c607140e481db155103f60a98d7881e3078c4f1837d0f7e07140f9839d01e102e62e380fd03ee02e400a9066817307dc2e2800f0352013c07e86970172046c354849f227620d41b291c320e2070c7358427149102e607e80b90062419c0d480fd017207e400881f683f30e7c0958f5083ef03f41d741c3873e06d64899074835303f40c7c04f20d5053e35490670956001c70740fd8b8e03f400d8015073e0b8a0a5c4511c5903f605c818f0b8a06a407e814f0022003c0a541a98bf617c478b414b829611440958e2e831f03f41cf814f02f7003c008918908a2446471d8e8911ce39f20bad0db11ce3d920a7c0b901fa1e242fd814f1de6114409581331c59054e6ec8dcd0ac2376a0a7c5fb08a217ec001879b1b9a005c095874e8297114471341398466091485b41259de63c040fb8e2c81fb013c2e2869d0232031e02780d0817302e483b85c7009e41ac34b862720d102e62e380b9018e035e00a811c8173031c06b80b9111211942fe86c103fe03f205cc0b9000600546ec40b98172202207ec01b1c59031e06b8125018e42b477a823b218a3bd4242842b0d5212b40088f60818f04e47798c2f18563c0c77f804b0296120424185050bfa12a48c480fd0ad6123c8cc8887088e106c45c848b0956166c06384008297189c7814139827242dc87880031bb2116c0a4c00f1d1104e624281390c4e42ea09cc4850bfa02e435484ad1ede114400b8e8c824b035c0fc81251de63c0c2fe84a908b6466471688b9095a04ce00b8ea2824b249c24281218c4e23da08cc04f03dd035e02781ef009e2674068c451001e3a02048c0071acd01762318d88809f017402780d106fa0242068c3230a560bca048c04f081e01740a1805d086a0242059c6f10165024602e80d10451022e143850e80a70f0c4ae404f804e02440298a2f01ae014c045800f0b8e013a078c283023d013e7db8e471f660f2c7d48a271446171417a8501009e3eba06bc05d004e010c06b805d0b8e249a06bc053145e014c045800f01ae3c0c71683cb1dea289c51185c505ea14040278efa81af014c045800f00ba03c400380d681e319941ee81c3093e23dc229882481af28bc06b40ef8666373a06bce151c46289c51182f50a02013c495405380ba014c0a1409180ba010a029c05d004e010c04580d70122001c02981b71de9024602e8053036e3852029c05d00a6024206bc08b00ba23dc2fd80d188a20246007882481170174114407f832206a41a38f0080bf005c506405d80fe0df42e3807f00be022c007801100ba027c28085290b8a009c068407f82e201fc0f98a2703c607143c28283062a083c057839d045d01fe048802700be171c045800f0022170403f80a5a0ce41d47cf8f5120e639ac09e906c8123171c04880d703e600440f18287145e1f5409181c30142029403284bd098e048206bc5c50122017c007802720ce41a41b1842c81a3419c83a906906c63d4422e8e6a8123171404581f303c60a1c3ea81230eea0192045c3af00bf022c207808b004e17140db81b30b8e05c402f800f0022170403f809f01de024413582690aca0a4c1bd8377050e048c22880d10c9a173403281cb01ae391c1818e8c8123009c2e3808b036e171402f800f002217040d9807f01de027c28e836d0b5e0bd40828345012203c42e6813881e317042e2833a81df06cc21485fb0be20d5c3068359084243e409e910681af06cc1cd917081230bd40078997036605c40a5407f93f201fc1358269056e0a1c0f68133023d01fe4fc85c1036e171c048807f03da0b5c196409193f217040db85c7007601fc0f6832d050e05ba03fc2b706ea0b7202fc5c102e206cc0458091004e17140db85c700be008c077807f04d609a415580d7050e07b423c847d0246047c3ea80650e960e7408c89fb06ba192c07840ef82e2022c013805f004617140db82b501de132425f839107a203c64cb82e280bf17040b881b3011602442e281b70b8e005c02f856500ff0cb41ca815280bf005c04f851d06da16bc0db838f0cc60494135837b06ee017c03f80f10c96265c1358293029206d40a24149829e09aa092c017013e14741b685af071e198c1c581b703660bd4501837101e2017e0a4805e81e3027c280802700fe192c0b88175024a0fc40c88ef921be436485880f121b905d60928843103905264fd8148812306dc01389f90b8202440a98269015a0a1c151802282a70cb4143839681230e2c15b846d0246054c25e839113b20fca045c5c5011602442e38011001e063c4fe852100ba0db42e08027146216bc29581b302e2264420681750aca0d74186810506d6019414188f50ba2099c4a0864b052603420bac991004e0e3c18b866304d60a4c1bd83770c961144068d1d5224a05f41008e9102f6034202ec5c70022003c0c789fd004e27e442c838d03da170402e8269050e047c0b580a300c205d4024405d861a)) (q (ReplayFast.packedGroup 6 0xa748e5825d00ee09dc099808880ef247400b8e88808b008c777804f006a17041ee8023051a427402290950192140403b80150202057203bc023051a170417382d4808b01141fa847b08fa102424e40458a0214a42938519080900d601a9069006a3b8c2e2803500ee01141b183872312150488c85c120e641b483587bb0c2641d203bc03500ee17141b18027085a419a03bc045006a17142e0800f002e0d8c1284045806a01060119062806b17141b18035008201fc77a91890ada446485e90c521821214197827722fa29fc8644041810a00d40228077015a0d8c8c491771dea431473f874d0aaa3ea402090c8815b008c01a9092810b003c03b407f8046424a03bc11d006b011402585fd006a01fc0128015001e02148c4913b223215b489f807701370cdc85790b71de60bd40ce899480ef17f48c4856d2232170404685fd22761fd489f91d5224a46e48a181ff05be1d148e580bd0e7e107c3b58cb307ca0a7414d82fd0ad201dc03c844d046e026a046ce831d0238b474482c70c263a2a042c5fd004639c40ff82df039642442fe913b0fea47548dc841f011a1daa03fc035008a01bc05680b90bfa475489291890ada44640f7879b09821d1414e808500fe37643098dda817317f489d87f523aa46e43cd81ff05be107c3b581cb011b01dc1fc808c815b01bc2e085c5006a17f400d8017231247548bb911910da44940f7874f044e0a7410081bd22f2159c41f878905ea05cc068827f0225029638d8f6b1ec610f40678f68810b000c03fc6771d4500d62fe8045004e00d4007807f23aa44ec892913f010a029473e874523960a7417e80111e4d02962fe918922ee0e0474480899c8e1d3471640858bfa4754892800f002201041de407f801e009c0118e7107024242020c01105a100d601385fd0b82010401a91d5224a000c7798ef9115e01fc41f403580de1b142e085c50bfa37648c491d522ee11246ea8d791ba62f143a6848905f600d42958dd70636376a020c5c1004e17f4037878905fe01040428ef31af23be41318986810b000c8be8dd880df008c3f4404f8046245a022c0230882245a011c5c5017228bc2e3802300de00541d7402380de013c34b80a5010a008c022826f1dda244c772404580de013c34b80b9008a02940428023075e22648b08501001e053c1fa83f709a2102404440a580de063a042c0a5002a01bc02780450172008c0dd8143010a08f483340a580de0eba042c5c1010a174c05681a9002e2084141811f03da1f54053844307ee1b8c233406f80de0294012802304de07e2052c35b00de0054052806f0046226485a90e9103e12b40088f68814b013c01190cf04020a041b291c30e820c843b381be80df170401181490b82008c05c883f00062acc44c8dd300de0bea011c0b9008a021401885c10046031c1d7800f00220292063c0230172011401880850222031c08c80310be2003c0af82ef049a3a1449288691252004409e8f668233003c0bd814a818f044402780c70be24332088c0230b82013c0f781110be22acc77d4111808a00c40888118828b41ac8398dbb20da41d40bb824c823300c405c91d51df235e403f8ef28223000c6ed84a11b99008e05c85c1008a00c40b887110a9e0dcc10c88210926054c13382ad0342008a022c0b9145e0112068c0fd00063bca022c5c10b8e0114834804f008a051405c869720d641b41b1907520e607cc36c8530808b01140a2804f217a057c1b18a6b1dea083c86384851226006c8564045828a034408c8159004a02e441080450bfa057c0fc91d5095207548929199040244c40cd875305ea05f413581a90221056605c8821008a17f4254919902b205260fb8d78823303440278118808b0a54191883d008904661ad90ce81a3051406881190bfa02e48ea845109ba07440a4800f1c5905262fe84a92332066c0128149149e1584723801b0c89074614a8045001e0a4c3828e8b1d1222c474141198bfa04642548451233205646bc8f011df229d413182a70eb23bca0acc0031bb2293c6c741198bfa02e44108171052a1acc191804505260a0c0f48705059a005c0a585fd000637646ed86991ba5034602781190bfa03420a2c14520d2076c0ac804f028a07440f9906a83a3087c0ed81d0843f05141d741f3a0e63b8c3fb8f9e83b7051405c8821089e054c18c8267055a0ebc0d0c11f101a06840b7821f04b505160f9815903b60514007820f85ee0d920a2c1db004a07cc0ac814503f312940a5417d9e4a1fdc48e414582fa07cc0ed81d102be05640ea800f067205120eacfb10fee296a0e8c15901720a540078293028b05c44a3814482fb013c85e81db03e60564027817d0022003c8678fab219a3d8c86581d51d0105f605c804f052a011400782930e0a07440be8799106a433c86688e92195076e0f98159009e07bc0ed81f91b9d076e0ed81f9800607de41f887d1df1076e0ed80b9052a0a4c4e7883e83e702e4410844f0632054c13382ad023e07cc0d0816f0486096a0f9c0b91042054c13382930e22011408c81f71b9e0d8c0f941f78bfa076c0f9c0030ace064477c41db9af2376406485070911054e14181528337066c7da41a986320ad4135419b949e43ba0a9c44f04c228ca05cc5c70b8a02e208dc8f70bda23e205cc0b9009e06a41be81c30336005451389e30022) (q (ReplayFast.packedGroup 6 0x37d41bf8e2c808317bc4964039806a008c0b88041008a078c0b281c5007200c4037c01b045e0a3c0834039806a01140f1802302be00e40378011213a287c48e406f80720114020803503c607140fe83a105ea17040d58023213a01bc44d8ab30bd643a2037c1c503fa178c11086fd020a0fdc20990b721b611dc6ec4039808a010401a81e3038a0e842e081650356008c0b88089014a026c046849900722acc24283a105ea078c0e2806f04ee01fc8be80830d9a294430083a514b900e60118035008201140f183a102e217040b281c50112029404d808d035600e486640a5801e08bc1478726807300d402080450b8202240f183a105ea008c0b8809b011a00e48be85eb219d00e68558dc7214600e4853409b872a1e141cb4089806a010402281e3038a06ac0118089013612145598011007602bc0d1816f04da42cc84c84b31ecd026e0448035008201140f181c50442178c1d081ab0046026c008803b011a3dcc50f90a88137078c1d080230dfa0d3404690cc811300d402080450b8206ac2f186670cc60e8417a81e3038a022423484850932026c01d80af034605bc13680a522fa020c366860114b90296022803503c601040d580890136071401d80af034605bc1368011090a17040119091212e3d642d882f1105a428419f909e813712140f181c50442178c33383a105ea02ac37e8061069e0c2403782770d9a1bc43c44089808a010401a81e3038a07f41d082f5004605c40448011007602bc0d1816f04da0b84046809b04b225bc8be81550bda07347bb409b80464252046c40f036e275a01dc3a103c61e141a6816f00764292044c035008201140f181c50442178c33383a101561bf4030834f081e07ba041c2770396071c17a917d0c0a1b3203fc3f907ea14040648603031501162e0804480fb47340764045800e249c2e28045090a008c03e8e1104ee387470d888f0bd60cbc2b6916122fa19d4711407d808a00d4020807d04ee386470d87bb065e388471186570e2203d41c98647052606bc49c407d80463842022c045000e387a022c045124101de43988d6808b01dc23f8035008201142e281b7000e0f844b48985053e37fc0c98e2080ab147402a40778082011413b85c5000e386c2d881b71c45011601180071c21010603b90c50046010403b8035008a1714849827712de0a4c14f90bd2182431c197807f219203d41b0407780ee011403e803512de078c2e290e30bde026a03ec023213901de0228041006a078c2e2802300ee1214313807d04ee25bc149829f00fe17bc3e3811501ea439203ed099214217bc06480b10a0e3e9203bc5c50046425486682770bde01fa022c943124e171400380410046384413b892111f212142f785cf22c245f4454812080830114862803500ee078c022804102e209dc044896f0106079c149829f074207143ea85c105ea07f403e825d10a21ef48928179031205bc33f90c6811309dc2e283fb00fd01de4a18045811200d404681e300ee010402281e7074207143ea82f503fa00d40f180031bb2004401d8f6b02de09b412c4045804e42dc01a85c5008a078c0018dd91f6643c42858279017a0fe40d28e888113010401a808d04ee17144b78293053a0a7c044807f0bea17bc052408d924e010404685ef09a9029687090e50c923d9a046c277115a0a7421c822880ef010401a808300ee023401a85c5008a078c4b7809b80fe095c194889a811b01dc01a80830082022613b85c50f8e01fe8c491771456097203bc5c5008200d4041811b0452001c00889851bfd01162fc85ef2215010601190930046009c8488041006a013c0f185c5004601140f381c50faa01f484c83c71ce101160118035009e171402280412132428484d8fa502ae227a020c02700464244011909d004600d402780830b8a011401390992142426c02086f1083a1d9400b800f025a127c0748f5908fa154c06d8521058616bc21d895e808b078c0e28221008342841e58e70806b0114771804520e6011401a80410b8a01dc0138697006209dc013889920d619cc4b4881f0d5a1a4c149849f0d4e41d203bc0451dc6011402085c500ee01fc044869720e609dc44c894520d5022601a81b700ed01fe0229073006a01042208077008a06dc34b85c520d6419c1f18f5100fe1704836801120ce06dc6dd8145078a0644061407f819e06d203bc0450082171403b907720e641bc197906a80ef01040228035004641cc1cf917d081e1462020c041008b171401a804500ee01fc77d8ef70be22a3c89280891d4604ac14e8ef3139e00c477e4089a31244641c385410b823be400880171af22aac046407f80ee00d402284410b82057c03f85f111320e6c43490cd124a183c018866704221eec13b8a570b4e0bbc25983730c16211c7b3852d07da004409a407f808a01dc01a85c1070e44ec8c48541227e446403f8089011a07fc001809b002a007c1134089a312446489d913f070e150400d8003013501fe8c4911922ee44ec89f91d5089244941c385410b8201fc04681ff05be1554260874507ca472c00181cb05260a740c482f504ae05bc04487e50e0a13e4052801103de376c6eb80f51bb102266ee808580223dba03fd1892232003c00b822703de080409581751ed2098c6c540778046011401a815f036e103c1cd8519227646248bc913f22ee) (ReplayFast.packedGroup 6 0x1f4035803b00c617e42f79061003e002401f804180160102035c06b0bf21714048406b80fe018c01d85c5001201ac01f407f803e002401f803b129d01ae03e800b1311018e21885c5007601f41ff405b8862086c2e089c50bc100ee03580c5007610c42e281e30532026201dc0c301b20314054806b0076070c031403b8186036403580c50152016c01d806280b701f406180d900d6031402d816900fe03242078a3b03c600fc00580ea80ff01f406180d900b600c407180c5015201ac07981e300fe071400880af1e8a068c50d816f01e218cc20b80e481e7036403140eb9db617b477040c5818a036606c80c314c5031606180d900fa031407d40e5a06e17b481a40e3a0a617b482640d980d601f421889db0b8a004c15880550b4210dc2e08414818b17b407a40a980fa36cc2f68db880ab10c414c821b0b82271c1a181e1109a0d72024c055144e288c115830b015216bc21783d1018a118422f804901d6283407189dd02cd02a651180a901b210fa061c01f0186018a06cc22b07de13cc02440c380d6007c11240c1897e0aac06c406380c617b4048c009007e002c03e8f0280c70024468803e801301ac218807d01860244007805905ca26846f2806300110246048800f00fa263a020c0411e1a17e478b4091801e02442fc800b1b390246035807d001e03046f182210bde379c4618090818703942f585f30c4a01ac218807d0185039603e800f05d5030e118800b04be018c78b40c180fa0bac0a385f91bd101f603e843100fa01ac0608013022503062e2807d0133004c158409593b6041c10b407d80fa046408880b9013201f403580c1036e171c04a84d700ee28bc01883a1024e046408d8935093227ac165863f077603cc56c8f9912ce3c7a060c07d023201ac04c81210b82171c0db8dad023227ac24c8077114e185417a8a2f006204a4165863f0776030c56c89d11e8a178c10880c1020e03944b1412986261c444e381c1015e068c0b782e10cfd048608c811b8022215a04cc09900f9046600f8032822301ac03e85c5060a1e8a03ec11100fa171400f80ec822301ac03e80130222044e14c81e30451044603e80130b8a0772083c3130cf1025604a81c680fb10c403e81070e42364a083c06b00fa06cc02380db1b3903b682085ef207503a67e485ef1f8901f60078431032a00fa035c0ed003e041c0198047080616f403580ed020e007c019804700fa400c00a8d9c80fb01ac0768107003e011c2fe8d95002a3f52035c0ed020e01f402381710756007c03580470bfa03a203ec0ed020e011c00f8033080617fc03e85fd129101f6023801f006601f47eb4107820e026c07641078bf603b400f90010bf628fa076c10701da0ebc2f88dd481db004c076410781da04162e2843081db40bc07685fd207503b681785f101da410207dc0fb1c1103b62e180ed020a00c481c8dad08d217143d188750022104c7a289eb1059041681785fb207a04060db904881f7001c76d40f583b23b82076d02f0bee410a03ec0db019e03b401cc047003e00bc01f882f044200e403e80f510f2075c12d865b02760c6c2ee8129097a06e207ac01f008e00bc00f803f09ae0bd48cb803f001e04da03ec039003e011c017803f044218c447184d705ea01f43aa8507233e3ffa03ec047003e00bc01f84d7063a0884152882f0e2221e412d864d0cb6104c0fd845907121aec24f86a300fa0ed2067c01f008e00fc36280ce81b7036c07a85f9003e011c01f80cf8036033a07ac0db0bde03d400f8047007e3b24001800f1b4503d606d80f50073007c023802f007e20bc0f5803881eb036c076c04701d3007c7e940db81b617e41ee80ed001603a2076c5f91e0503a600f803f1fbe101c11088c30e05036e2fa801f0bf23c6c2fc85f5001640aa068c4370a4a0fda067c01f1fe2011c85d40c9a0b217b482e40c78bf600d2061c917003e27ac82290471daa40fc3578277045902fe4ad852d11ae0c9431880b10b160f9a04ec527004e11f451284ed09b216742c2408187ea0ea41f940639186080c205858f10ea155c03180bf013a020205cd0430bd64102056c37d008e007c0568469129e1efc01c86670d160ab407d82670356172417682e90d4e1a8c3b887b705b617a427785e509a502b64a780ad0172199c34582ad04ce0bb43538771014a1ff205cc803015b0df402391d5228600e4333868b055a099c17686a70ee2127c1e080a5897a0e6204dc01f1045023600f87a8811314a40d3406f86a600fa01ac03500dd020e0928efc80df007c01f816100bb007c3ff404f801600fa022c01f11c5010e002800b10be01746b74039803e244201ac00f0047219400fc5c7004605c401a8043003e00c402281e302ca01bc0e2401f8b8a00e477d80350072008c0218015009e1fa44c2801f1d45011654b80438086171401c8efb0072011401a81e3038a07f40e382f50106464c149829f113617ac2f68f011e06073477e4083804600e4777407f8b82078c0e3803b013501162e280391df600d40f180390742071417a81fd008a00d40f180391136013e2f78ef4808b008c77740438086011403f8039006a013c04783b9045101fe2e280391df60114011807f122e004401c8ef71d46103c0db829d1d62133c781407f80720992022c0390452003c0218ef50b8a23e42f784a922be)))) (q (q (ReplayFast.packedGroup 6 0x1214049800920763f040f180b10c4e4122049c07d001240ec002800b1aea00440078ea11cce020e256812080fb04f481c405b804e40e4041807d004a016c004903b0236399c41781e31091020e03e8081804a1c8a03ec009207602b402d882f00fa078c007884880fb003c6ba800f0016364a02dc0092076016c00780ac80b720a400487b92075015600b80928013002402a404982d20122004c07d081e002202ac05b00aa1ca203ec05b00aa40f2033c8050185015601084310286002420785c500aa004c2e08151215e432c86690cf050a374202dc05b086201f401085c10b8a050c00c801300aa02fc319806703c60e840a982f504da105c095814d212d019e23484310b8200842e2814300aa02348cc91cd0012007400c85c7016e1404292851b06ce02042d78575086604e4041405b8e52019c81987290d7e04f481c812700b5054600c8e80819f018c71940398072033a0a7c85d1fe9052e00f8f448293018c48a4147830610c20a1c445001101a6034803e827712141ed4117860203aa089c8b3208503e613980de81e33d947af80d30e39026603f90408113141c089407f94c24114044903d1daa215c03f87790022005404c8f44814712b428480aa81131ca402f902f00cf03c4420405f8276017c7a28729004e40e48228ed50286215c0018e07001e399c033904901f20c0c7cd8089028d019e703800f1cce3b544fc8027207232e465e85ff036e0d54410849320763e6c2e0811f024607b481f80a300ce0fe408b40f9801e399c01390390de2272482180f91f36103c0a3c3cb207503e607c85010a1611ec23e895d207613b41c883d08277215c0139039208a003c733811b207600440db840f013e41247cd850114f9016e82380d50ada446407d8ed48013051c00980090042040a004c147002600642e28149029606dc02d805d029e17140a581b702a2051c00c805b00ba05242e3807d002605341d585c10276363c00482131f6104ee00e815303c60f54400813b02821404378830101f1054e0c081c482a3051c03e878507ad053e6ea90e1084e03ca0a6c3ab21321b4c73882132135052e0a38013003a07bc087874e8293051c00985c104e1051e00f85c520823e6c2e3904501aa221c0a381b72092032c819830101923b520a3c5c1028e007c81c808d239a40fc06a91190b8e411481e810f1e8a00446d683c50762104c1fb850104663b520a3c01f0279051600f80351fa103d62e28fbe815f3d8c86990d101ea432a02bc01d00320f3c057814d0b3a015a0a1c0071da904f600a885682770d7c70f4135895a036207ac4b501e904ce08d903a825b450c048412b84ba4242056c11b1ccd000600080ac8073000401c40bd800202f2094c001130903e600080f8824f0004250412180021cfa08dc00106790456000875a82270004358411180020922087c0010255042600087d6812f000404b4107800214c207dc0010c2503d6000876881e7000412040ed80021faa075c00109d503a6000896881cb00041f440e380021b0a06fc0011159036e000918681b3000435440d580024622068c00122750326000917c818b00041f540c380021b7a060c00122f10166513830b062a288c20780110cce178c02c843f023e035427980c0817f00041b240b980fe1de2057c10f08460422055c0010cf502a60008566813312b481c4029850e0a242e084ff005209aa04ac001090d024600091d4811b0004254407f8002455a01ac0010069017602e8e6700261e6a03bc3c51d05010615c881a805300a41ba81970f1500ce0138e7d00661ee4020403380663a1a035c5c7086101060db8e7e8067000403584310b8e17042e281b7004e3a0c744807f0a0200cc23f807708f100ce0008e851cfe10c48c8915d1bda2a240198e8b07a60102019c001231215b48ea85510d5e19bc0098607006635b203fc00108621704741847d00ef127c12580131ad901ae7338063803e011c01f4009878a3eb2000c009020a0002004c009004a215c046800880670f142ea40018002018c035803300ee007405f407780ee01fa040c411010101de03b8063006610c40358095072a276c004802503c60e8437e8a4d0fa901fe183800880ef0064019c00900c60004012803300b20242019c06b00660004031800900ee01fc04880311031024601980b880ef14b403b868080ff00cc048807f0171024603581b7000101fe0008063006601ac1d58009004a1c8c42485c70742078c2e082110cce178c38b81c50b4e02ac32180df0fd901ae0198063000200241fe806b00ab016c068805480fb276c4f189ef0745016e218821b05321b4402d81c9068607844f7832a80d7000c07540338012001400f80010066018c004802510d6016401f40638012018c2f880031df5018e2a68008808310c42e085c704120854031801d0081018e218819902fd01062e080410b8e1c440318395055e113c25b86a3064e054427883c90e6614ac27140638e2228cc0f6816f06de1f92020c38f044620ac15f81d7027500061b18009004a04740318041022a17bc0048a8900021c22020c04101d9018e020800908620014074404187fe007c023829701b6011c00f8881001100ee38c805a8013018c03e803b00fe02442f69057003e002401f806b0081024603f803b00d6018c82a801f001200fc03e804080ff) (ReplayFast.packedGroup 6 0x12c01781e4809701640368035009601340af80290e510136025805900da00d4014804c8097012c036803500b601d402e800f0102024c6d685bd207e025400b8f448127012c03a808780320172040c06d006a0414823407580da00d402d811b020a40ea025c06d006a016c025807510ea04142099047011a473440b85bd1e8a40fc00880f31b5901d60368035020a381a025c04b00da00d4082884080db02040178105205d016e04985c5086203a2014c2bb0d9200a421840598b8a021c082806d001a01642e2805b1f8101b602c802f028a041407a405980da016401a802f20c5016602c802f001a01d404d851901b6239204dc02f081e41a408d80171cd501d603680c700b228fa036c06d02be10c4819805920921394073406d82be10c4064405b803e005c01f40598b8a01640238431036e40ec013903900b6046c0194059886200bc05b4053848e029c5034037802e0032015c427040a00aa006c0370862170401b800d002609c2006c037001a01d403680b100a6016400981b7081e199c3c48489033e0294280811080b3016401b801900261e6c08d811c80db00dc009803700b2026c00c802f0f3601b405ad0711b760a14837406d907e00b621380d1106a03cc6ea84db1bad003601b8013006e016421880750096057c07e87f9096a0a84036809122863b4c1d980cd005a0b6405a84e9001a1db4070407580ea00da04dc105006d01b608a80fc80b3009c0818013006f03f4036829d006e0164075802f004e026a075c03500d9016600f810c806f03f401b806d0226046400f802f00b203e407583790211044e017801f0a52016401f85970079042600f8fdf01f30a7400f8117037a3e02036c06d0f4600bc81785c5006e040403682ff01a244fc82089231c0d0326017902e80db00bc8178037036e412442b800f1cce0bfc4e480fd208606dc82482ff1daa03240de904500da28e2074c027207100de01b8027207200d401b802f004e40c4013802f003e3f5407e829d013703e47724081805e026a01bc03701fa02040588059003e00fc074800f1b4d03a600f803f053a03a40078d72810340ec01b811b0f9d00de07e80370006007c76a403781020014017829d0212026c001809101d600dc17e849f070a0112084c1bd013503f63a7810908623d1401a80fc8213004c0a540fd805e3d4206fc02f004e419c01a9038819700bc41140c3801e215a058c5c7016102de7e080351fa502c601784310153208c01a8728814700446b6402f800e007c0138023001e0174237811b005d016614e80df02c602a2011c023000d01260fa803e805f001c00f80a30162012401f8169005d01260248055117901260588007003e013c05b8059009229a205bc0b1009e289c003801f02d2017417a8a230a0202fc05b8007003e0df447140b78c52266c3ee4055800e0014094800b00a902c64a78007003e3fca051c0070127007c043c02708dd013e01d8007003e013c003803b003e002c105407380e600ba03ec0fd1ba101ce005803b810e3bd401d8eef000e007c1608007000a04a402acea3002235e201dc007003e0b04058803b00aa01f40688805000a0df40498073014602dc17a80c3002235c2061c509100e02aa05bc007003e05c40e381c9048608bc145865c815700446c340a3800e0014049801700e7035488c80ab0036028c75c8e9f00e63aca051c90b0706077c0518f08815702ac6b48d8702b635ba055c091228600540924093800e011c0489125000a3c746c480931d5e0a9c62a800f1c65024e0038047000a00446c4407d800e007c1608047016200ec78d8f1901aa024488c9125000a361403e8eb70f6607f43a980111d5501f64db80151e0d00ee77e8a2705ea0df4058807d000e007c160804700763c4c75a850901a200141ef8d8100223aa44cd80928077001c513830b0162007c16080470b7e0b4c0488005224a02ac148826705263154716801b001e00ec6bd40ab855a1aec35040879dfa02ac04386f70163015477b40ab800e02ac056c01f08dd02ae003801f09860b02043c007003e0b040238f0280ab015403e887a80ab001c013801f08de001c00f82c10156011c78180551dea0f2c2528e2c80ab001c00f82c1008e3c0c03e80d1100a015477780cb12790156003801f0582011c78180d522ee021c13a8ea300aa3ac2055c007003e001416040938e6238c203ec007003e0b040238f0300fa001c00f82c11dfa003c003818d0896017203ec007003e213c160403b821e35ba004c5a10b5e0db2003c03b0012001c009801d00fa1fa4114874f07420bd408487f880771efc0584009800e004c0108019001200ec055811d0126040a055c0070026002408e8007041a01f401d80130032002404680bf0fd220fc114879b22be18cc20b827d03c602b4055823f140100ee003807d13b61b4410d803b109a047a058c00700fa276c4f78786815b01f40f1800702de05940cb40ab80fa001c0b781990621024e3dc811b1d0d01f6218800680b7003c391400794c2001c02d903c800f001c7cd807d0126002481d85070225024e0038093015a01f4004903b007e3dfc28380ab002e12b479740ad800e02b403e8009207617147cd8507208236b48d287cc815b001c2e28f9b00fa0094004903b0a0e21240f19041105e469473340079daa001c70390451daa)) (q (ReplayFast.packedGroup 6 0x1204425842508320da200ac009005e043c0574011801242f485f90c7218a038c7b0400d8b82004400480d5223202448a1801300320084017807d015e034c00680770765004600880150012008400bc013005e043c0f74015801242f477a90c5090a04d4025401180123d9c7b18f6b1ed2223c88c856d01f63a8a007c00900023d8c09d8ea2801b0094017883f01a600da005c029218e431485f8ef5090a036408384af04da1a7c7b040078b8a0122002c049003e215c004801f207a004400a8f45005e12b401940018016001401e8007003e00047f9400b807a001c00f8005001a00fa000c03d000e007c0028c9719260004011808d2332457c05f862900d2005c01c850701ca0314330807b2002111c2a2857109be0c0425180c101da03fc06e829d027d001601e8007003e21940028015005d0016005803d000e011c0008023002e006c0078011019e3dbc002808f2191006e0118001007a001c00b801f0a120c041ec82348003006c000803d000e007c0d8803e8047002401e8007003e008c01f800f029d008e00482ce802f005c01180550079008e00b801b800222f200bc009007a001c00f803f00023fd47c28fe100e20f340068a2d09ae00bc7f9900105ea14141ec83348003000401e8007003e006c01f884f002a0002002c03d000e007c429808504f500060048017007a00bc5178001011a15dc8af800521aa1c3c74082f9017a010c28085b9025e25b403c4005807a28bc017808d2332000400b80231d1a141436a8e3b005e00f400380010046005c00f803f000a028a011c009011a47341ee803d145e02f432f845b012e28047b7856321e5000601e8007003e005c01f800b1dea002401e8007003e005c01f82cf007a001c017801f002e00fc002810f0076001c00f803f024e00040558eac802f005c01280230079005e00b802e808700f40228006802f00f4517800f009a0024003801f029e003400b80431b390136004803d000e003c517801f07ba053c00b804300de118c799400187ba001c018800080970084017403d947a3f4c00f902f00260eba01bc12d0b5900be08180ad002640e2013c027005d00ce2e3904501723b52013c0270012007c007885d1b3d009e0138033003e003c42f8d9c806700cc01b803d00960134007801f1b2e011c6e5404d8956141405d89b90826003c6e4847109ae0884326880b05ea1c14033404b803e0224022831f09ae01ca01ec00f1b9900de01a801f001e1692019c00f003e04da017c00f003236b2013c019001e009c6db8035001a3702013c027006a00bc0048127001a36fa017c00d1b79009e0048daf024e36c2006c169009d0026004800d02be032a004c03500121c94006c00d007e009c00f800900960262013c027001a00fc004801f1cce04cc004800d007e007c81986bf0012003401f801f1daa00bc13b80e70201009e0138009001a00fc00f9038805f007c00480c8801b07d4004801f0185002600e800d0012004c3f44009805e012c0138029003a00cc15982a9006e103c05884310116006408f810b007a098402b81ed001227f4206852100c2094c029403d805e00a400e8037086200cc0c282a90032042c159808b023e02c41348147049e0af44fe4037886201ac01b801d00660acc15482690052027c1a2803d023e0d2c0a3403d806e00cc01782151536051a01bc033056600bc00e82a90052012c14382890026047c2e08215006e06dc51180090a3a0d0419d864707da094c114403780660a1c014801d0512004c091804b05920984050816d0dd6002428a8ec100ca08a2019c02f04ce0d2421882830066088c0b58186806710c40cb87a1023d00be01b802f015204c401940378b8200ce01b802700664244013804d00a200f401b90b1010e009c01490b9216a012c85982050862163403690ba80a3013401e80370096009c028805d00be00a485890b3216a42e470981d3040a163411c90bb00b242b202fc0370066009c84840518032013601b80de807b00dc0264033801a005c01b803d00c60144017802720ce00cc031800d0096009c00e904d035a06dc81d4051801a00dc013801d209d00f60068037004e00bc01e9079003a00d4827403d806e00f4026c02f004e419a01ec03d004e03dc73e403d804e42ea01bc075007a01440198427006e0134046811b061e473424f83b1058a016e00980ee80a300dc01e8075009a014400e800d0052012c738909903e2425a028c03d00ea0134025805d040a109c028403d803200de026803d010200dc819804b2082199402f4037810201d4026821d01a200dc8e6913f1cce16b44c680f7093e0bf482488391f3500f6017805b007a007c35f405b80ea013402580812082016c03f903280b7012c82081cf0ec600dc02d4081806a013203ac04d21b2020421880810126426c03a90eb0096438406a856d10b638742e3806d21d243b40598efc812700740064081806a410a03ac029003a003484d404d805e013401e801f00ea012c81780811cd6004c05a4081805e007c00c902e809b01d40af8431005e0cc404080c9005e06340498063005e39bc0a4804d084e175a049c44b14510206007802f148901d6017906c80db27bc2e380290cb245940db8821003a07b40918009013e1454760806480b300a400e805880b70edc7334059809601ac04e404d803e) (q (ReplayFast.packedGroup 3 0x12bc05c8a548023012c00885c1001a004c0688091040e450c00a80870056000200ac0010756189401482551ba6009c016805c802300242e0800d0052004c2e3800f01aa44640088dd7006201f2008c0290122450c00e802101e2043c017400f8012004c0f7400d8b8e003484e801d1eb200840049095005e23b409a400d803a17040068f6101ae00240489143217a00bc02d8812801b004400685c1001e00240188016801f00c40178f651ece3dac0078f6f0026362c0a085d901e50046004800d0c4a17040088031003200bc05780d30122035406c914309ba4464122853d002a3d947b38c511ed63db471d86af001e) (ReplayFast.packedGroup 2 0x600d40004003800a1c9400140058862057c001c005001e012400280070012000c00e8ea3004200bc2568121003238b2001c005003a000c0248005000e00240108013003200bc6c580831ad9002600485c1001a00a400890bd218e0054020800a802b002477a90bd1ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35859 : (runProg 6 (evenMask 217) (s35859,get4 s35859 0) p35859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h57 h67 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have good : Claims4 f s35859 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3675,(R (R Z7530 u34 34) u98 98),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1161,Z5369,Z1161,Z1161⟩,⟨(R Z1950 u34 34),Z6120,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2736,(R (R Z6949 u34 34) u98 98),Z2736,Z2736⟩⟩,⟨⟨Z336,Z3867,Z7664,Z336⟩,⟨Z1333,Z5548,Z1333,Z1333⟩,⟨Z2139,Z6336,Z2139,Z2139⟩,⟨Z2988,(R (R Z7130 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨Z647,Z4956,Z7811,Z647⟩,⟨Z1485,Z5716,Z1485,Z1485⟩,⟨Z2295,Z6528,Z2295,Z2295⟩,⟨Z3208,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u67 Z968 67),Z5147,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),(R Z6758 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7399,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3741,Z7556,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1190,Z5395,Z1190,Z1190⟩,⟨Z1993,(R Z6178 u74 74),Z1993,Z1993⟩,⟨Z2780,(R (R Z6999 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨Z383,Z4789,(R (R Z7696 u34 34) u98 98),Z383⟩,⟨Z1376,Z5581,Z1376,Z1376⟩,⟨Z2191,Z6372,Z2191,Z2191⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7175 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z697,Z4979,Z697,Z697⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨Z2334,Z6580,Z2334,Z2334⟩,⟨Z3261,Z7295,Z3261,Z3261⟩⟩,⟨⟨Z1027,Z5211,Z1027,Z1027⟩,⟨(R u96 Z1654 96),Z5861,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),Z6800,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,Z7429,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3793,(R (R Z7592 u34 34) u98 98),(R u67 Z176 67)⟩,⟨(R u32 Z1221 32),Z5448,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,(R Z6220 u74 74),Z2027,Z2027⟩,⟨Z2823,Z7069,Z2823,Z2823⟩⟩,⟨⟨Z518,Z4921,(R (R Z7743 u34 34) u98 98),Z518⟩,⟨Z1405,Z5657,Z1405,Z1405⟩,⟨Z2223,Z6416,Z2223,Z2223⟩,⟨Z3103,(R Z7206 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z761,Z5006,Z761,Z761⟩,⟨(R u32 Z1532 32),Z5776,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z6648,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,Z7317,Z3328,Z3328⟩⟩,⟨⟨Z1070,Z5263,Z1070,Z1070⟩,⟨Z1818,Z5976,Z1818,Z1818⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6827,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3559,(R (R Z7491 u34 34) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3831,Z7626,(R (R Z296 u66 66) u69 69)⟩,⟨Z1281,Z5496,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z6280,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,Z7093,Z2891,Z2891⟩⟩,⟨⟨Z591,Z4937,(R (R Z7759 u34 34) u98 98),Z591⟩,⟨(R u96 Z1440 96),Z5695,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),Z6468,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,(R Z7226 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u2 Z895 2),Z5035,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u32 Z1575 32),Z5810,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z6712,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3422,(R (R Z7354 u34 34) u98 98),Z3422,Z3422⟩⟩,⟨⟨Z1126,Z5309,Z1126,Z1126⟩,⟨Z1885,Z6040,Z1885,Z1885⟩,⟨(R u114 Z2670 114),Z6859,(R u114 Z2670 114),(R u114 Z2670 114)⟩,⟨Z3645,(R (R Z7512 u34 34) u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3699,Z7535,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1167,Z5376,Z1167,Z1167⟩,⟨Z1959,(R (R Z6132 u34 34) u98 98),Z1959,Z1959⟩,⟨Z2749,Z6966,Z2749,Z2749⟩⟩,⟨⟨Z346,Z3871,Z7672,Z346⟩,⟨Z1342,Z5558,Z1342,Z1342⟩,⟨(R Z2158 u34 34),Z6352,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u114 Z2992 114),(R (R Z7134 u34 34) u98 98),(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4967,Z7845,(R (R Z665 u69 69) u73 73)⟩,⟨Z1489,Z5727,Z1489,Z1489⟩,⟨Z2314,(R (R Z6540 u34 34) u98 98),Z2314,Z2314⟩,⟨Z3224,(R Z7263 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z989,Z5189,Z989,Z989⟩,⟨(R u32 Z1642 32),Z5836,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R Z6763 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,Z7403,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3759,Z7562,(R u2 Z153 2)⟩,⟨Z1196,Z5408,Z1196,Z1196⟩,⟨Z1997,(R Z6188 u74 74),Z1997,Z1997⟩,⟨Z2790,(R Z7039 u74 74),Z2790,Z2790⟩⟩,⟨⟨Z403,Z4848,Z7713,Z403⟩,⟨Z1388,Z5586,Z1388,Z1388⟩,⟨Z2202,Z6392,Z2202,Z2202⟩,⟨(R Z3050 u115 115),(R Z7182 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z720 u74 74),Z4991,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1514,Z5750,Z1514,Z1514⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7303,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1037,Z5223,Z1037,Z1037⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z6804,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3522,(R (R Z7445 u34 34) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3813,(R (R Z7596 u34 34) u98 98),(R Z193 u66 66)⟩,⟨(R u96 Z1236 96),Z5460,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6236,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7073,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4925,(R (R Z7747 u34 34) u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨Z1409,Z5668,Z1409,Z1409⟩,⟨Z2228,Z6432,Z2228,Z2228⟩,⟨Z3108,(R Z7210 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z773,Z5015,Z773,Z773⟩,⟨(R u96 Z1546 96),Z5780,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6664,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,Z7324,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5269,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1843,(R (R Z5992 u34 34) u98 98),Z1843,Z1843⟩,⟨(R u114 (R Z2574 u98 98) 114),Z6835,(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩,⟨Z3566,Z7496,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z300,Z3852,(R (R Z7644 u34 34) u98 98),Z300⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5505,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2083,Z6296,Z2083,Z2083⟩,⟨Z2959,Z7105,Z2959,Z2959⟩⟩,⟨⟨(R Z613 u74 74),Z4941,(R (R Z7763 u34 34) u98 98),(R Z613 u74 74)⟩,⟨(R u96 Z1450 96),Z5700,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z6484,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),(R Z7233 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u114 Z922 114),Z5045,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u32 Z1579 32),Z5814,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z6731 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3428,(R (R Z7358 u34 34) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z1130,Z5330,Z1130,Z1130⟩,⟨(R (R Z1896 u5 5) u33 33),Z6056,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2679 u115 115),Z6880,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3652,Z7517,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3706,Z7541,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1178,Z5380,Z1178,Z1178⟩,⟨(R Z1976 u98 98),Z6148,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2756 u50 50),(R (R Z6982 u34 34) u98 98),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z360,Z3875,(R (R Z7688 u34 34) u98 98),Z360⟩,⟨(R Z1359 u74 74),Z5563,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2165,Z6360,Z2165,Z2165⟩,⟨Z3006,Z7141,Z3006,Z3006⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4971,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1500,Z5731,Z1500,Z1500⟩,⟨Z2319,(R (R Z6550 u34 34) u98 98),Z2319,Z2319⟩,⟨Z3248,(R Z7277 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z999,Z5194,Z999,Z999⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2459 48),Z6784,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3488,Z7407,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z7569,Z158⟩,⟨Z1200,Z5413,Z1200,Z1200⟩,⟨Z2014,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2014,Z2014⟩,⟨Z2797,(R Z7047 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z471,Z4893,(R (R Z7735 u34 34) u98 98),Z471⟩,⟨Z1396,Z5624,Z1396,Z1396⟩,⟨Z2207,Z6400,Z2207,Z2207⟩,⟨Z3075,(R (R (R Z7192 u34 34) u74 74) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z735,Z4995,Z735,Z735⟩,⟨Z1518,Z5760,Z1518,Z1518⟩,⟨Z2343,Z6612,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7309,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1041,Z5229,Z1041,Z1041⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6811,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3528,(R (R Z7449 u34 34) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z262,Z3823,Z7603,Z262⟩,⟨(R u96 Z1245 96),Z5474,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R (R Z6253 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2841,Z7083,Z2841,Z2841⟩⟩,⟨⟨(R u67 Z555 67),Z4929,(R (R Z7751 u34 34) u98 98),(R u67 Z555 67)⟩,⟨Z1413,Z5681,Z1413,Z1413⟩,⟨Z2236,Z6448,Z2236,Z2236⟩,⟨Z3115,(R Z7215 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5019,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1556 96),Z5787,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2373,Z6680,Z2373,Z2373⟩,⟨Z3384,(R (R Z7333 u34 34) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z1104,Z5292,Z1104,Z1104⟩,⟨(R Z1865 u98 98),Z6016,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2647,(R (R Z6841 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3615,Z7501,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z320,Z3857,(R (R Z7648 u34 34) u98 98),Z320⟩,⟨Z1314,Z5526,Z1314,Z1314⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6310 u34 34) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7118 u34 34) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4945,(R (R Z7767 u34 34) u98 98),Z618⟩,⟨(R u96 Z1457 96),Z5705,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z6500,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,(R Z7246 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z936,Z5056,Z936,Z936⟩,⟨(R u96 Z1600 96),Z5823,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R Z6749 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,Z7372,Z3436,Z3436⟩⟩,⟨⟨Z1138,Z5340,Z1138,Z1138⟩,⟨(R (R Z1919 u69 69) u97 97),Z6084,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2688 49),(R Z6903 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3661,(R (R Z7522 u34 34) u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3719,Z7550,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1186,Z5389,Z1186,Z1186⟩,⟨Z1984,Z6164,Z1984,Z1984⟩,⟨(R Z2760 u50 50),(R (R Z6995 u34 34) u98 98),(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨Z378,Z3881,(R (R Z7692 u34 34) u98 98),Z378⟩,⟨Z1370,Z5574,Z1370,Z1370⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6364 u34 34) u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7166,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z692,Z4975,Z692,Z692⟩,⟨Z1505,Z5742,Z1505,Z1505⟩,⟨Z2329,(R (R Z6564 u34 34) u98 98),Z2329,Z2329⟩,⟨Z3255,(R Z7288 u74 74),Z3255,Z3255⟩⟩,⟨⟨Z1017,Z5198,Z1017,Z1017⟩,⟨(R u96 Z1650 96),Z5857,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R (R Z6796 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3769,(R (R Z7588 u34 34) u98 98),(R u67 Z172 67)⟩,⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,(R Z6206 u74 74),Z2019,Z2019⟩,⟨(R Z2809 u51 51),Z7057,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u2 Z477 2),Z4905,(R (R Z7739 u34 34) u98 98),(R u2 Z477 2)⟩,⟨Z1400,Z5647,Z1400,Z1400⟩,⟨Z2212,(R (R Z6409 u34 34) u98 98),Z2212,Z2212⟩,⟨Z3086,(R Z7200 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z746,Z5000,Z746,Z746⟩,⟨(R u32 Z1522 32),Z5766,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,Z6632,Z2347,Z2347⟩,⟨Z3320,Z7313,Z3320,Z3320⟩⟩,⟨⟨(R Z1064 u17 17),Z5239,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u67 Z1798 67),Z5934,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2487 112),Z6817,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3536,Z7476,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z289,Z3827,Z7613,Z289⟩,⟨(R (R Z1275 u9 9) u17 17),Z5486,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),Z6264,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2872,Z7088,Z2872,Z2872⟩⟩,⟨⟨(R Z561 u73 73),Z4933,(R (R Z7755 u34 34) u98 98),(R Z561 u73 73)⟩,⟨(R u32 Z1425 32),Z5687,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R (R Z6456 u34 34) u98 98),Z2240,Z2240⟩,⟨Z3125,(R Z7219 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5030,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1560 96),Z5793,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),Z6696,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R (R Z7343 u34 34) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z1121,Z5303,Z1121,Z1121⟩,⟨Z1869,Z6032,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6845 u34 34) u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3619,Z7505,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3861,Z7656,(R (R Z326 u3 3) u5 5)⟩,⟨Z1328,Z5538,Z1328,Z1328⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6322,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2984,Z7126,Z2984,Z2984⟩⟩,⟨⟨Z634,Z4949,Z7790,Z634⟩,⟨Z1479,Z5712,Z1479,Z1479⟩,⟨(R u112 Z2281 112),Z6515,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,(R (R (R Z7251 u34 34) u74 74) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5091,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1604 96),Z5827,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩,⟨⟨Z1145,Z5360,Z1145,Z1145⟩,⟨Z1924,(R Z6104 u74 74),Z1924,Z1924⟩,⟨(R u49 Z2698 49),(R Z6913 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3668,(R (R Z7526 u34 34) u98 98),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3677,Z7531,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1163,Z5370,Z1163,Z1163⟩,⟨Z1953,Z6124,Z1953,Z1953⟩,⟨Z2742,Z6952,Z2742,Z2742⟩⟩,⟨⟨(R u67 Z343 67),Z3868,Z7666,(R u67 Z343 67)⟩,⟨Z1335,Z5550,Z1335,Z1335⟩,⟨Z2142,Z6340,Z2142,Z2142⟩,⟨(R u114 Z2989 114),(R (R Z7131 u34 34) u98 98),(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨Z648,Z4958,Z7823,Z648⟩,⟨Z1486,Z5721,Z1486,Z1486⟩,⟨Z2304,Z6532,Z2304,Z2304⟩,⟨Z3210,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u67 Z970 67),Z5164,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1624,Z5832,Z1624,Z1624⟩,⟨(R u112 Z2432 112),(R Z6759 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7400,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3742,Z7557,(R u67 Z139 67)⟩,⟨Z1192,Z5396,Z1192,Z1192⟩,⟨Z1994,(R Z6179 u74 74),Z1994,Z1994⟩,⟨(R Z2784 u117 117),(R (R Z7000 u34 34) u98 98),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z391,Z4802,Z7698,Z391⟩,⟨Z1377,Z5582,Z1377,Z1377⟩,⟨Z2193,Z6380,Z2193,Z2193⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7178 u34 34) u74 74) u98 98),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z705,Z4981,Z705,Z705⟩,⟨Z1511,Z5747,Z1511,Z1511⟩,⟨Z2335,Z6584,Z2335,Z2335⟩,⟨Z3262,Z7296,Z3262,Z3262⟩⟩,⟨⟨Z1029,Z5218,Z1029,Z1029⟩,⟨(R u96 Z1655 96),Z5862,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),Z6801,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3517,Z7433,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3794,(R (R Z7593 u34 34) u98 98),(R u67 Z177 67)⟩,⟨(R u96 Z1229 96),Z5453,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,(R Z6224 u74 74),Z2028,Z2028⟩,⟨Z2833,Z7070,Z2833,Z2833⟩⟩,⟨⟨Z519,Z4922,(R (R Z7744 u34 34) u98 98),Z519⟩,⟨Z1406,Z5659,Z1406,Z1406⟩,⟨Z2225,Z6420,Z2225,Z2225⟩,⟨Z3104,(R Z7207 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z766,Z5012,Z766,Z766⟩,⟨(R u32 Z1533 32),Z5777,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6652,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3330,Z7319,Z3330,Z3330⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5264,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R u114 (R u113 Z2553 113) 114),Z6828,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3560,Z7492,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3842,(R (R Z7633 u34 34) u98 98),(R Z297 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5497,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),Z6284,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2892,Z7094,Z2892,Z2892⟩⟩,⟨⟨Z599,Z4938,(R (R Z7760 u34 34) u98 98),Z599⟩,⟨(R u96 Z1444 96),Z5696,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z6472,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,(R (R (R Z7228 u34 34) u74 74) u98 98),Z3147,Z3147⟩⟩,⟨⟨(R u2 Z897 2),Z5036,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u32 Z1576 32),Z5811,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R (R Z6721 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3424,(R (R Z7355 u34 34) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z1127,Z5311,Z1127,Z1127⟩,⟨(R Z1892 u33 33),Z6044,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2671,Z6862,Z2671,Z2671⟩,⟨Z3647,Z7513,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3701,Z7537,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1172,Z5377,Z1172,Z1172⟩,⟨Z1960,Z6136,Z1960,Z1960⟩,⟨Z2750,Z6970,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u69 69),Z3872,Z7678,(R Z350 u69 69)⟩,⟨(R Z1354 u74 74),Z5560,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2159,Z6354,Z2159,Z2159⟩,⟨(R Z2995 u121 121),(R (R Z7135 u34 34) u98 98),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4968,Z7847,(R (R Z666 u69 69) u73 73)⟩,⟨Z1497,Z5728,Z1497,Z1497⟩,⟨Z2315,(R (R Z6542 u34 34) u98 98),Z2315,Z2315⟩,⟨Z3234,(R Z7266 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z992,Z5191,Z992,Z992⟩,⟨(R u96 Z1643 96),Z5837,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R (R Z6769 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,Z7404,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3760,Z7563,(R u2 Z154 2)⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨Z1998,(R (R (R Z6193 u34 34) u74 74) u98 98),Z1998,Z1998⟩,⟨Z2791,(R Z7041 u74 74),Z2791,Z2791⟩⟩,⟨⟨Z404,Z4861,Z7714,Z404⟩,⟨Z1389,Z5597,Z1389,Z1389⟩,⟨Z2203,Z6395,Z2203,Z2203⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7184 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z721,Z4992,Z721,Z721⟩,⟨Z1515,Z5751,Z1515,Z1515⟩,⟨Z2340,Z6600,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7305,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1038,Z5224,Z1038,Z1038⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z6805,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,(R (R Z7446 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z247,Z3820,Z7598,Z247⟩,⟨(R u96 Z1238 96),Z5462,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6244,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2838 u115 115),Z7078,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4926,(R (R Z7748 u34 34) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨Z1410,Z5669,Z1410,Z1410⟩,⟨Z2229,Z6436,Z2229,Z2229⟩,⟨Z3109,(R Z7211 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z774,Z5016,Z774,Z774⟩,⟨(R u96 Z1547 96),Z5784,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6668,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z7325,Z3337,Z3337⟩⟩,⟨⟨Z1095,Z5284,Z1095,Z1095⟩,⟨(R Z1844 u34 34),Z5996,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2628,Z6838,Z2628,Z2628⟩,⟨Z3589,Z7498,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z308,Z3854,(R (R Z7645 u34 34) u98 98),Z308⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5508,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2084,Z6300,Z2084,Z2084⟩,⟨Z2962,(R (R Z7108 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨(R Z614 u74 74),Z4942,(R (R Z7764 u34 34) u98 98),(R Z614 u74 74)⟩,⟨(R u96 Z1451 96),Z5702,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z6488,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7234 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u114 Z924 114),Z5046,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u32 Z1580 32),Z5815,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),Z6734,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3430,(R (R Z7359 u34 34) u98 98),Z3430,Z3430⟩⟩,⟨⟨Z1131,Z5332,Z1131,Z1131⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6062 u34 34) u98 98),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2682 49),Z6883,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3656,Z7519,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3708,Z7542,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1180,Z5381,Z1180,Z1180⟩,⟨Z1977,Z6152,Z1977,Z1977⟩,⟨(R Z2757 u50 50),(R (R Z6992 u34 34) u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z366,Z3876,(R (R Z7689 u34 34) u98 98),Z366⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨(R Z2183 u98 98),(R (R Z6361 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3009,Z7146,Z3009,Z3009⟩⟩,⟨⟨Z671,Z4972,Z671,Z671⟩,⟨Z1501,Z5732,Z1501,Z1501⟩,⟨Z2326,(R (R Z6552 u34 34) u98 98),Z2326,Z2326⟩,⟨Z3249,(R Z7282 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1005,Z5195,Z1005,Z1005⟩,⟨(R u96 Z1647 96),Z5853,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),Z6793,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,Z7408,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R (R Z7578 u34 34) u98 98),Z159⟩,⟨(R u32 Z1209 32),Z5414,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2015,(R Z6200 u74 74),Z2015,Z2015⟩,⟨Z2801,(R Z7052 u74 74),Z2801,Z2801⟩⟩,⟨⟨Z472,Z4900,(R (R Z7736 u34 34) u98 98),Z472⟩,⟨Z1397,Z5628,Z1397,Z1397⟩,⟨Z2208,Z6402,Z2208,Z2208⟩,⟨Z3077,(R Z7193 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z739,Z4996,Z739,Z739⟩,⟨Z1519,Z5763,Z1519,Z1519⟩,⟨Z2344,Z6616,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7310 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1042,Z5231,Z1042,Z1042⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6813,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3530,(R (R Z7450 u34 34) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z267,Z3824,Z7604,Z267⟩,⟨(R u96 Z1247 96),Z5477,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R (R Z6254 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,(R (R Z7085 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u67 Z556 67),Z4930,(R (R Z7752 u34 34) u98 98),(R u67 Z556 67)⟩,⟨(R u32 Z1414 32),Z5683,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,Z6450,Z2237,Z2237⟩,⟨Z3119,(R Z7216 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5020,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1557 96),Z5788,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6684,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,Z7335,Z3385,Z3385⟩⟩,⟨⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R Z1866 u98 98),Z6020,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2648,(R (R Z6842 u34 34) u98 98),Z2648,Z2648⟩,⟨Z3616,(R (R Z7502 u34 34) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3858,(R (R Z7649 u34 34) u98 98),(R (R Z321 u3 3) u5 5)⟩,⟨Z1315,Z5529,Z1315,Z1315⟩,⟨Z2110,(R (R Z6312 u34 34) u98 98),Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),Z7122,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4946,(R (R Z7768 u34 34) u98 98),Z621⟩,⟨(R u96 Z1458 96),Z5706,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z6504,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3175,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z941,Z5059,Z941,Z941⟩,⟨(R u96 Z1601 96),Z5824,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R Z6750 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7378,Z3437,Z3437⟩⟩,⟨⟨Z1139,Z5342,Z1139,Z1139⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6088,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2692 49),(R Z6906 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3663,(R (R Z7523 u34 34) u98 98),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3733,Z7551,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1187,Z5391,Z1187,Z1187⟩,⟨Z1988,Z6168,Z1988,Z1988⟩,⟨(R u114 Z2771 114),(R (R Z6996 u34 34) u98 98),(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨Z379,Z3885,(R (R Z7693 u34 34) u98 98),Z379⟩,⟨Z1371,Z5576,Z1371,Z1371⟩,⟨(R (R Z2187 u74 74) u98 98),Z6368,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7167,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z693,Z4976,Z693,Z693⟩,⟨Z1506,Z5743,Z1506,Z1506⟩,⟨Z2330,(R (R Z6568 u34 34) u98 98),Z2330,Z2330⟩,⟨Z3258,(R Z7289 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1018,Z5200,Z1018,Z1018⟩,⟨(R u96 Z1651 96),Z5858,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z6797,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,(R (R Z7413 u34 34) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3771,(R (R Z7589 u34 34) u98 98),(R u67 Z173 67)⟩,⟨(R u32 Z1216 32),Z5423,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,(R Z6208 u74 74),Z2024,Z2024⟩,⟨(R Z2810 u51 51),(R (R Z7058 u34 34) u98 98),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z478,Z4907,(R (R Z7740 u34 34) u98 98),Z478⟩,⟨Z1401,Z5648,Z1401,Z1401⟩,⟨Z2217,(R (R Z6410 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3087,(R Z7203 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z747,Z5001,Z747,Z747⟩,⟨(R u32 Z1523 32),Z5767,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,Z6636,Z2348,Z2348⟩,⟨Z3322,Z7314,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5252,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u67 Z1800 67),Z5956,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6819 u34 34) u98 98),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3553,Z7482,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z293,Z3828,Z7616,Z293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5487,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6268,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2873,Z7089,Z2873,Z2873⟩⟩,⟨⟨Z567,Z4934,(R (R Z7756 u34 34) u98 98),Z567⟩,⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z6460,Z2241,Z2241⟩,⟨(R Z3126 u57 57),(R Z7222 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5031,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1561 96),Z5794,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6700,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7345,Z3395,Z3395⟩⟩,⟨⟨Z1122,Z5306,Z1122,Z1122⟩,⟨(R Z1870 u98 98),(R Z6034 u74 74),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6846 u34 34) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3620,Z7506,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3862,Z7661,(R u67 Z331 67)⟩,⟨Z1329,Z5541,Z1329,Z1329⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6324,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2985,Z7127,Z2985,Z2985⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4950,Z7802,(R (R Z639 u5 5) u9 9)⟩,⟨Z1481,Z5713,Z1481,Z1481⟩,⟨(R u112 Z2285 112),Z6516,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3205,(R (R (R Z7252 u34 34) u74 74) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5135,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z5828,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R Z6755 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,Z7391,Z3447,Z3447⟩⟩,⟨⟨Z1147,Z5362,Z1147,Z1147⟩,⟨Z1932,Z6108,Z1932,Z1932⟩,⟨(R u49 Z2699 49),(R Z6915 u74 74),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3670,(R (R Z7527 u34 34) u98 98),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3680,Z7532,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1164,Z5374,Z1164,Z1164⟩,⟨Z1954,Z6128,Z1954,Z1954⟩,⟨Z2743,Z6957,Z2743,Z2743⟩⟩,⟨⟨(R u67 Z344 67),Z3869,Z7668,(R u67 Z344 67)⟩,⟨Z1337,Z5551,Z1337,Z1337⟩,⟨Z2146,Z6344,Z2146,Z2146⟩,⟨(R u114 Z2990 114),(R (R Z7132 u34 34) u98 98),(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z654,Z4960,Z7826,Z654⟩,⟨Z1487,Z5724,Z1487,Z1487⟩,⟨Z2312,(R (R Z6534 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3211,(R Z7258 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u67 Z979 67),Z5172,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u32 Z1632 32),Z5833,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R Z6760 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,(R (R Z7401 u34 34) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7559,Z141⟩,⟨Z1193,Z5404,Z1193,Z1193⟩,⟨Z1995,(R Z6180 u74 74),Z1995,Z1995⟩,⟨Z2787,Z7015,Z2787,Z2787⟩⟩,⟨⟨Z392,Z4822,Z7707,Z392⟩,⟨Z1379,Z5583,Z1379,Z1379⟩,⟨Z2198,Z6384,Z2198,Z2198⟩,⟨(R Z3048 u121 121),(R Z7179 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z706,Z4983,Z706,Z706⟩,⟨Z1512,Z5748,Z1512,Z1512⟩,⟨Z2336,Z6588,Z2336,Z2336⟩,⟨Z3264,(R (R Z7297 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z1031,Z5220,Z1031,Z1031⟩,⟨(R u96 Z1656 96),Z5863,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),Z6802,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3519,(R (R Z7434 u34 34) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z186,Z3799,(R (R Z7594 u34 34) u98 98),Z186⟩,⟨(R u96 Z1232 96),Z5455,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,(R Z6228 u74 74),Z2029,Z2029⟩,⟨(R (R Z2834 u115 115) u117 117),Z7071,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z522,Z4923,(R (R Z7745 u34 34) u98 98),Z522⟩,⟨Z1407,Z5660,Z1407,Z1407⟩,⟨Z2226,Z6424,Z2226,Z2226⟩,⟨Z3105,(R Z7208 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z771,Z5013,Z771,Z771⟩,⟨(R u32 Z1534 32),Z5778,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z6656,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R (R Z7322 u34 34) u98 98),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5266,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1828,(R (R Z5989 u34 34) u98 98),Z1828,Z1828⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R Z6829 u34 34) u98 98),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3561,Z7493,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3847,Z7635,(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5498,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z6288,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨Z611,Z4939,(R (R Z7761 u34 34) u98 98),Z611⟩,⟨(R u96 Z1445 96),Z5697,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6476,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7229 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5042,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1577 32),Z5812,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z6727,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3425,(R (R Z7356 u34 34) u98 98),Z3425,Z3425⟩⟩,⟨⟨Z1128,Z5312,Z1128,Z1128⟩,⟨(R (R Z1893 u5 5) u33 33),Z6046,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2673,Z6874,Z2673,Z2673⟩,⟨Z3649,Z7514,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u34 34),Z3703,Z7538,(R (R u2 Z61 2) u34 34)⟩,⟨Z1175,Z5378,Z1175,Z1175⟩,⟨(R Z1971 u98 98),Z6140,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2754,(R (R Z6972 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨Z353,Z3873,Z7681,Z353⟩,⟨Z1355,Z5561,Z1355,Z1355⟩,⟨(R Z2161 u34 34),Z6356,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2999,(R (R Z7136 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z668 u69 69),Z4969,Z7848,(R Z668 u69 69)⟩,⟨Z1498,Z5729,Z1498,Z1498⟩,⟨Z2316,(R (R Z6544 u34 34) u98 98),Z2316,Z2316⟩,⟨Z3235,(R Z7267 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z993,Z5192,Z993,Z993⟩,⟨(R u96 Z1644 96),Z5848,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),Z6779,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3464,Z7405,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3761,Z7566,(R u2 Z156 2)⟩,⟨Z1198,Z5411,Z1198,Z1198⟩,⟨Z2004,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2004,Z2004⟩,⟨Z2795,(R (R (R Z7043 u34 34) u74 74) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z405,Z4875,(R (R Z7733 u34 34) u98 98),Z405⟩,⟨Z1390,Z5604,Z1390,Z1390⟩,⟨Z2204,Z6396,Z2204,Z2204⟩,⟨Z3052,(R Z7186 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),Z4993,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1516,Z5752,Z1516,Z1516⟩,⟨Z2341,Z6604,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7306,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1039,Z5225,Z1039,Z1039⟩,⟨(R (R Z1786 u33 33) u51 51),Z5867,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z6808 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,(R (R Z7447 u34 34) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3821,Z7600,(R u2 Z258 2)⟩,⟨(R u96 Z1241 96),Z5463,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6248,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7081,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4927,(R (R Z7749 u34 34) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,⟨Z2231,Z6440,Z2231,Z2231⟩,⟨Z3113,(R Z7213 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z775,Z5017,Z775,Z775⟩,⟨(R u96 Z1548 96),Z5785,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6672,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,Z7328,Z3339,Z3339⟩⟩,⟨⟨Z1101,Z5288,Z1101,Z1101⟩,⟨Z1852,Z6008,Z1852,Z1852⟩,⟨Z2645,(R (R Z6839 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3613,Z7499,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z309,Z3855,(R (R Z7646 u34 34) u98 98),Z309⟩,⟨Z1307,Z5521,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6304,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7113,Z2965,Z2965⟩⟩,⟨⟨Z616,Z4943,(R (R Z7765 u34 34) u98 98),Z616⟩,⟨(R u96 Z1452 96),Z5703,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6492,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7236 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u114 Z927 114),Z5053,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u32 Z1582 32),Z5816,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z6738 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7360 u34 34) u98 98),Z3433,Z3433⟩⟩,⟨⟨Z1133,Z5336,Z1133,Z1133⟩,⟨Z1899,(R (R Z6064 u34 34) u98 98),Z1899,Z1899⟩,⟨(R u49 Z2686 49),(R (R Z6891 u34 34) u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3658,Z7520,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3710,Z7544,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1181,Z5386,Z1181,Z1181⟩,⟨Z1978,Z6156,Z1978,Z1978⟩,⟨Z2758,(R (R Z6993 u34 34) u98 98),Z2758,Z2758⟩⟩,⟨⟨Z374,Z3877,(R (R Z7690 u34 34) u98 98),Z374⟩,⟨Z1363,Z5565,Z1363,Z1363⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z6362 u34 34) u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3018,Z7154,Z3018,Z3018⟩⟩,⟨⟨Z676,Z4973,Z676,Z676⟩,⟨Z1503,Z5738,Z1503,Z1503⟩,⟨Z2327,(R (R Z6556 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3252,(R Z7283 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1014,Z5196,Z1014,Z1014⟩,⟨(R u96 Z1648 96),Z5855,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),Z6794,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3498,Z7409,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z7583,Z160⟩,⟨(R u32 Z1210 32),Z5415,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,(R Z6202 u74 74),Z2016,Z2016⟩,⟨Z2802,Z7053,Z2802,Z2802⟩⟩,⟨⟨(R u2 Z473 2),Z4903,(R (R Z7737 u34 34) u98 98),(R u2 Z473 2)⟩,⟨Z1398,Z5629,Z1398,Z1398⟩,⟨Z2209,Z6404,Z2209,Z2209⟩,⟨Z3078,(R Z7196 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z741,Z4997,Z741,Z741⟩,⟨(R u32 Z1520 32),Z5764,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,Z6624,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7311,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1044,Z5233,Z1044,Z1044⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6814,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3531,(R (R Z7451 u34 34) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z287,Z3825,Z7607,Z287⟩,⟨Z1254,Z5480,Z1254,Z1254⟩,⟨(R u112 Z2058 112),(R (R Z6256 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,Z7086,Z2866,Z2866⟩⟩,⟨⟨Z557,Z4931,(R (R Z7753 u34 34) u98 98),Z557⟩,⟨(R u32 Z1418 32),Z5684,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨Z3120,(R (R (R Z7217 u34 34) u74 74) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5028,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1558 96),Z5789,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),Z6688,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,Z7338,Z3388,Z3388⟩⟩,⟨⟨Z1114,Z5301,Z1114,Z1114⟩,⟨(R Z1867 u98 98),Z6024,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6843 u34 34) u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3617,Z7503,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3859,(R (R Z7650 u34 34) u98 98),(R (R Z322 u3 3) u5 5)⟩,⟨Z1316,Z5534,Z1316,Z1316⟩,⟨(R (R Z2130 u97 97) u121 121),Z6316,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7124,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4947,Z7770,Z622⟩,⟨Z1466,Z5707,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6508,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5072,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1602 96),Z5825,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6751 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,Z7381,Z3443,Z3443⟩⟩,⟨⟨Z1140,Z5353,Z1140,Z1140⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6092,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2693 49),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3665,(R (R Z7524 u34 34) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3735,Z7553,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1188,Z5393,Z1188,Z1188⟩,⟨Z1989,(R Z6172 u74 74),Z1989,Z1989⟩,⟨(R u114 Z2777 114),(R (R Z6997 u34 34) u98 98),(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨Z380,Z4744,(R (R Z7694 u34 34) u98 98),Z380⟩,⟨Z1374,Z5577,Z1374,Z1374⟩,⟨(R (R Z2188 u74 74) u98 98),Z6369,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7168,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z4977,Z694,Z694⟩,⟨Z1507,Z5744,Z1507,Z1507⟩,⟨Z2332,Z6572,Z2332,Z2332⟩,⟨Z3259,(R Z7292 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1022,Z5203,Z1022,Z1022⟩,⟨(R u96 Z1652 96),Z5859,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),Z6798,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,Z7421,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3773,(R (R Z7590 u34 34) u98 98),(R u67 Z174 67)⟩,⟨(R u32 Z1218 32),Z5427,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R Z6212 u74 74),Z2025,Z2025⟩,⟨(R Z2813 u51 51),Z7064,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u2 Z479 2),Z4911,(R (R Z7741 u34 34) u98 98),(R u2 Z479 2)⟩,⟨Z1402,Z5649,Z1402,Z1402⟩,⟨Z2218,(R (R Z6411 u34 34) u98 98),Z2218,Z2218⟩,⟨Z3099,(R Z7204 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z748,Z5002,Z748,Z748⟩,⟨(R u32 Z1530 32),Z5774,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z6640,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7315,Z3324,Z3324⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5255,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u67 Z1809 67),Z5960,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z6820,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3555,Z7489,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3829,Z7617,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5490,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z6272,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2876,Z7090,Z2876,Z2876⟩⟩,⟨⟨Z588,Z4935,(R (R Z7757 u34 34) u98 98),Z588⟩,⟨(R u32 Z1431 32),Z5693,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z6461,Z2242,Z2242⟩,⟨(R Z3130 u57 57),(R Z7223 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5033,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1572,Z5798,Z1572,Z1572⟩,⟨(R u112 Z2386 112),Z6704,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,Z7346,Z3397,Z3397⟩⟩,⟨⟨Z1124,Z5307,Z1124,Z1124⟩,⟨Z1871,(R Z6035 u74 74),Z1871,Z1871⟩,⟨(R u114 Z2665 114),(R (R Z6847 u34 34) u98 98),(R u114 Z2665 114),(R u114 Z2665 114)⟩,⟨Z3642,Z7507,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3863,Z7662,(R u67 Z332 67)⟩,⟨Z1330,Z5543,Z1330,Z1330⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6328,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u114 Z2986 114),(R (R Z7128 u34 34) u98 98),(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4951,Z7804,(R (R Z643 u5 5) u9 9)⟩,⟨Z1483,Z5714,Z1483,Z1483⟩,⟨(R u112 Z2286 112),Z6520,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3206,(R (R (R Z7253 u34 34) u74 74) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5137,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z5829,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R Z6756 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3449,Z7394,Z3449,Z3449⟩⟩,⟨⟨Z1148,Z5363,Z1148,Z1148⟩,⟨Z1934,Z6112,Z1934,Z1934⟩,⟨(R u49 Z2700 49),(R Z6916 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3671,(R (R Z7528 u34 34) u98 98),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3682,Z7534,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1165,Z5375,Z1165,Z1165⟩,⟨Z1958,(R (R Z6130 u34 34) u98 98),Z1958,Z1958⟩,⟨Z2748,(R (R Z6961 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨(R u67 Z345 67),Z3870,Z7669,(R u67 Z345 67)⟩,⟨Z1338,Z5555,Z1338,Z1338⟩,⟨Z2155,Z6348,Z2155,Z2155⟩,⟨Z2991,(R (R Z7133 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨Z660,Z4966,Z7836,Z660⟩,⟨Z1488,Z5726,Z1488,Z1488⟩,⟨Z2313,(R (R Z6536 u34 34) u98 98),Z2313,Z2313⟩,⟨Z3222,(R Z7261 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5186,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1635 32),Z5834,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2434 112),(R Z6762 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7402,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3758,Z7560,(R u2 Z152 2)⟩,⟨Z1195,Z5405,Z1195,Z1195⟩,⟨Z1996,(R Z6186 u74 74),Z1996,Z1996⟩,⟨Z2789,(R Z7037 u74 74),Z2789,Z2789⟩⟩,⟨⟨Z395,Z4825,Z7712,Z395⟩,⟨Z1380,Z5585,Z1380,Z1380⟩,⟨Z2201,Z6388,Z2201,Z2201⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7181 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4985,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1513,Z5749,Z1513,Z1513⟩,⟨Z2338,Z6592,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7298,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1036,Z5221,Z1036,Z1036⟩,⟨(R u96 Z1657 96),Z5864,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),Z6803,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3521,(R (R Z7444 u34 34) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z187,Z3810,(R (R Z7595 u34 34) u98 98),Z187⟩,⟨(R u96 Z1235 96),Z5458,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6232 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7072 u34 34) u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z531,Z4924,(R (R Z7746 u34 34) u98 98),Z531⟩,⟨Z1408,Z5666,Z1408,Z1408⟩,⟨Z2227,Z6428,Z2227,Z2227⟩,⟨Z3107,(R Z7209 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z772,Z5014,Z772,Z772⟩,⟨(R u32 Z1535 32),Z5779,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6660,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5267,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R Z1839 u34 34),(R (R Z5990 u34 34) u98 98),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6832,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3564,Z7494,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3848,(R (R Z7643 u34 34) u98 98),(R Z299 u66 66)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5503,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z6292,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R (R Z7097 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨(R Z612 u74 74),Z4940,(R (R Z7762 u34 34) u98 98),(R Z612 u74 74)⟩,⟨(R u96 Z1446 96),Z5699,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6480,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7230 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z920,Z5044,Z920,Z920⟩,⟨(R u32 Z1578 32),Z5813,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3427,(R (R Z7357 u34 34) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z1129,Z5321,Z1129,Z1129⟩,⟨(R (R Z1894 u5 5) u33 33),Z6048,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2674,Z6877,Z2674,Z2674⟩,⟨Z3651,Z7515,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3704,Z7539,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1177,Z5379,Z1177,Z1177⟩,⟨(R Z1972 u98 98),Z6144,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2755 u50 50),Z6980,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z359,Z3874,Z7684,Z359⟩,⟨(R Z1356 u74 74),Z5562,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2162 u34 34),Z6359,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3005,Z7139,Z3005,Z3005⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4970,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1499,Z5730,Z1499,Z1499⟩,⟨Z2318,(R (R Z6548 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3236,(R Z7271 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z996,Z5193,Z996,Z996⟩,⟨(R u96 Z1645 96),Z5849,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R (R Z6783 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,Z7406,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3762,(R (R Z7568 u34 34) u98 98),(R u2 Z157 2)⟩,⟨Z1199,Z5412,Z1199,Z1199⟩,⟨Z2006,(R (R (R Z6195 u34 34) u74 74) u98 98),Z2006,Z2006⟩,⟨Z2796,(R Z7044 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u2 Z470 2),Z4882,(R (R Z7734 u34 34) u98 98),(R u2 Z470 2)⟩,⟨Z1395,Z5621,Z1395,Z1395⟩,⟨Z2205,Z6398,Z2205,Z2205⟩,⟨Z3054,(R Z7187 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4994,Z724,Z724⟩,⟨Z1517,Z5757,Z1517,Z1517⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7307,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1040,Z5227,Z1040,Z1040⟩,⟨(R (R Z1787 u3 3) u33 33),Z5868,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),Z6809,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3527,(R (R Z7448 u34 34) u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z261,Z3822,Z7601,Z261⟩,⟨(R u96 Z1242 96),Z5473,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6252,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4928,(R (R Z7750 u34 34) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1412,Z5679,Z1412,Z1412⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨Z3114,(R Z7214 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5018,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1549 96),Z5786,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z6676,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨Z1102,Z5291,Z1102,Z1102⟩,⟨Z1854,Z6012,Z1854,Z1854⟩,⟨Z2646,(R (R Z6840 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3614,Z7500,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z310,Z3856,(R (R Z7647 u34 34) u98 98),Z310⟩,⟨Z1311,Z5524,Z1311,Z1311⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6308,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7117,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4944,(R (R Z7766 u34 34) u98 98),(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5704,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R (R Z6496 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R (R (R Z7238 u34 34) u74 74) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5055,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1599 96),Z5819,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z6748 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R (R Z7361 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z1134,Z5337,Z1134,Z1134⟩,⟨(R (R Z1918 u97 97) u117 117),Z6080,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2687 49),Z6892,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3660,Z7521,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3716,Z7545,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1185,Z5388,Z1185,Z1185⟩,⟨Z1983,Z6160,Z1983,Z1983⟩,⟨(R Z2759 u50 50),(R (R Z6994 u34 34) u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z377,Z3880,(R (R Z7691 u34 34) u98 98),Z377⟩,⟨Z1368,Z5570,Z1368,Z1368⟩,⟨(R Z2185 u74 74),(R (R Z6363 u34 34) u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7159,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z678,Z4974,Z678,Z678⟩,⟨Z1504,Z5741,Z1504,Z1504⟩,⟨Z2328,(R (R Z6560 u34 34) u98 98),Z2328,Z2328⟩,⟨Z3254,(R Z7286 u74 74),Z3254,Z3254⟩⟩,⟨⟨Z1016,Z5197,Z1016,Z1016⟩,⟨(R u96 Z1649 96),Z5856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),Z6795,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3500,Z7410,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z7587,Z161⟩,⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2017,(R Z6204 u74 74),Z2017,Z2017⟩,⟨Z2807,Z7055,Z2807,Z2807⟩⟩,⟨⟨Z475,Z4904,(R (R Z7738 u34 34) u98 98),Z475⟩,⟨Z1399,Z5630,Z1399,Z1399⟩,⟨Z2210,Z6408,Z2210,Z2210⟩,⟨Z3080,(R Z7198 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z742,Z4999,Z742,Z742⟩,⟨(R u32 Z1521 32),Z5765,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2346,Z6628,Z2346,Z2346⟩,⟨Z3318,Z7312,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5234,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1796,Z5872,Z1796,Z1796⟩,⟨(R u112 Z2485 112),Z6816,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3533,(R (R Z7452 u34 34) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z288,Z3826,Z7611,Z288⟩,⟨Z1255,Z5484,Z1255,Z1255⟩,⟨(R u112 Z2061 112),Z6260,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2869,Z7087,Z2869,Z2869⟩⟩,⟨⟨(R u67 Z558 67),Z4932,(R (R Z7754 u34 34) u98 98),(R u67 Z558 67)⟩,⟨(R u32 Z1420 32),Z5685,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,(R (R Z6454 u34 34) u98 98),Z2239,Z2239⟩,⟨Z3121,(R Z7218 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5029,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1559 96),Z5792,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),Z6692,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,Z7342,Z3393,Z3393⟩⟩,⟨⟨Z1116,Z5302,Z1116,Z1116⟩,⟨(R Z1868 u98 98),Z6028,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6844 u34 34) u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3618,Z7504,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3860,(R (R Z7651 u34 34) u98 98),(R (R Z323 u3 3) u5 5)⟩,⟨Z1317,Z5536,Z1317,Z1317⟩,⟨(R (R Z2131 u73 73) u97 97),Z6320,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u114 Z2983 114),Z7125,(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨Z628,Z4948,Z7783,Z628⟩,⟨Z1474,Z5708,Z1474,Z1474⟩,⟨(R u112 Z2280 112),Z6512,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5078,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z5826,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R Z6752 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,Z7382,Z3445,Z3445⟩⟩,⟨⟨Z1143,Z5359,Z1143,Z1143⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6100,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2694 49),(R Z6908 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3666,(R (R Z7525 u34 34) u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3739,Z7555,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1189,Z5394,Z1189,Z1189⟩,⟨Z1990,(R Z6176 u74 74),Z1990,Z1990⟩,⟨(R u114 Z2778 114),(R (R Z6998 u34 34) u98 98),(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨Z382,Z4778,(R (R Z7695 u34 34) u98 98),Z382⟩,⟨Z1375,Z5580,Z1375,Z1375⟩,⟨Z2189,Z6371,Z2189,Z2189⟩,⟨Z3035,(R Z7173 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z695,Z4978,Z695,Z695⟩,⟨Z1509,Z5745,Z1509,Z1509⟩,⟨Z2333,Z6576,Z2333,Z2333⟩,⟨Z3260,Z7294,Z3260,Z3260⟩⟩,⟨⟨Z1025,Z5208,Z1025,Z1025⟩,⟨(R u96 Z1653 96),Z5860,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),Z6799,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,(R (R Z7424 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3774,(R (R Z7591 u34 34) u98 98),(R u67 Z175 67)⟩,⟨(R u32 Z1219 32),Z5430,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,(R Z6216 u74 74),Z2026,Z2026⟩,⟨Z2821,Z7066,Z2821,Z2821⟩⟩,⟨⟨Z512,Z4913,(R (R Z7742 u34 34) u98 98),Z512⟩,⟨Z1404,Z5652,Z1404,Z1404⟩,⟨Z2219,(R (R Z6412 u34 34) u98 98),Z2219,Z2219⟩,⟨Z3101,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z749,Z5004,Z749,Z749⟩,⟨(R u32 Z1531 32),Z5775,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z6644,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7316,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5257,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5964 u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z6822,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3557,Z7490,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3830,Z7623,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5495,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z6276,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2890,Z7092,Z2890,Z2890⟩⟩,⟨⟨Z590,Z4936,(R (R Z7758 u34 34) u98 98),Z590⟩,⟨(R u32 Z1432 32),Z5694,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z6464,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3131 u57 57),(R Z7225 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z883,Z5034,Z883,Z883⟩,⟨(R u32 Z1573 32),Z5801,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),Z6708,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,(R (R Z7353 u34 34) u98 98),Z3399,Z3399⟩⟩,⟨⟨Z1125,Z5308,Z1125,Z1125⟩,⟨Z1873,(R Z6036 u74 74),Z1873,Z1873⟩,⟨(R u114 Z2666 114),Z6858,(R u114 Z2666 114),(R u114 Z2666 114)⟩,⟨Z3644,Z7511,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3866,Z7663,(R u67 Z333 67)⟩,⟨Z1332,Z5547,Z1332,Z1332⟩,⟨Z2136,Z6332,Z2136,Z2136⟩,⟨(R u114 Z2987 114),(R (R Z7129 u34 34) u98 98),(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4952,Z7808,(R (R Z644 u5 5) u9 9)⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨(R u112 Z2287 112),Z6524,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z967,Z5146,Z967,Z967⟩,⟨(R u96 Z1607 96),Z5830,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),(R Z6757 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,Z7398,Z3451,Z3451⟩⟩,⟨⟨Z1160,Z5365,Z1160,Z1160⟩,⟨(R Z1946 u34 34),Z6116,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2734,(R (R Z6922 u34 34) u98 98),Z2734,Z2734⟩,⟨Z3672,(R (R Z7529 u34 34) u98 98),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35859 ok35859)
