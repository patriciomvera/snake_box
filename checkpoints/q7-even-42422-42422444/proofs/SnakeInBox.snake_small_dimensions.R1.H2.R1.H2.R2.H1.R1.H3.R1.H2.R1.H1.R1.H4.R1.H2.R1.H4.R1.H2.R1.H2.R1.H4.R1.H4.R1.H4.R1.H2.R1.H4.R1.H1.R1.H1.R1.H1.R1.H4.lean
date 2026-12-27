import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37421 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3195211) (lf 747687708432056346) (lf 2113540)) (node (lf 846771849111306380) (lf 9371873817837565493278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410416455883) (lf 747686059164614682) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 1098956383799328780) (lf 16846250155) (lf 16846250155))) (node (node (lf 1216014783430770703) (lf 3473789) (lf 1107978977828323370) (lf 1216014783430770703)) (node (lf 31339638579221) (lf 9372026952319524274228) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 17248370730) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923153974) (lf 1108019658147938316) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 972878685320454280) (lf 9371873810140984098832) (lf 9224443984833743274022) (lf 972878685320454280)) (node (lf 67624193450035) (lf 9150666042126304673878) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 15972966510) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728991) (lf 9076870019049658892302) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 98967590600869) (lf 7896044218846057807900) (lf 115462009143366) (lf 98967590600869)) (node (lf 17114325175) (lf 90170759168014) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 738675010411118600) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 137455329034260) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630375) (lf 3424599) (lf 91269800181786) (lf 1630375)) (node (lf 131403519221927) (lf 9371909852132142661672) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849485) (lf 134151224377370) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 7748308127873434304524) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82208726765350394861289480) (lf 6420169578360718196752) (lf 945866983428735050) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 9298122883533751631926) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933397) (lf 11945787425) (lf 5704933397) (lf 5704933397)) (node (lf 9372063017957968232630) (lf 1098962981003411470) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 981886983952629915) (lf 7600842268271616311320) (lf 9224263843047671382058) (lf 981886983952629915)) (node (lf 105015911211163) (lf 1157503178686709768) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 141303754948726) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099197104318) (lf 97867541135380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875364007) (lf 9298140883638609985564) (lf 135253487173706) (lf 127005875364007)) (node (lf 2105533) (lf 1157555955648282638) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 1071946880395362312) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 1071946881334886422) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490069641) (lf 3244399) (lf 108861986488346) (lf 13490069641)) (node (lf 3288719377) (lf 7896026214343152943150) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 16375906433) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200477232) (lf 7305658327697637818380) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 46732801155093) (lf 8855148803294062952464) (lf 135256306122870) (lf 46732801155093)) (node (lf 135801968418983) (lf 8043735281518988918842) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 13288874054) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 8781397854696597929998) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224588) (lf 6641539521041959993372) (lf 1126034058670719018) (lf 990895282853224588)) (node (lf 8389107771) (lf 1071945231127920648) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 9076428662987640897544) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 909820588183601172) (lf 3260675) (lf 3260675))) (node (node (lf 101716168319113) (lf 9150368773764572102686) (lf 16510779510) (lf 101716168319113)) (node (lf 630789) (lf 111061479538708) (lf 630789) (lf 630789)) (node (lf 2105553) (lf 9076563770976462258184) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 1098971777633435670) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112710479126669) (lf 3342711) (lf 801732004143317030) (lf 112710479126669)) (node (lf 16174686353) (lf 9150512897748741242926) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157555957258895398) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 1098987170125365260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282224791) (lf 9371729694952907980816) (lf 1098987171870195750) (lf 12282224791)) (node (lf 8120639541) (lf 8043744299713359953998) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 1157555959674814538) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501134010) (lf 9224173755661961019406) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 122608365592731) (lf 8043555121041219354652) (lf 9076743938051301589042) (lf 122608365592731)) (node (lf 1564735) (lf 945832893064945676) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 90169080446984) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 1071965570347876372) (lf 3244301) (lf 3244301))) (node (node (lf 128655344107691) (lf 7822257243650597011486) (lf 128655344107691) (lf 128655344107691)) (node (lf 1035945575865450695) (lf 1157522970835828758) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503777959) (lf 9224281838754483224584) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 111060741341206) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1409392645) (lf 3342667) (lf 909817295017689114) (lf 1409392645)) (node (lf 26941189316623) (lf 9150566932148176764958) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860593524939) (lf 801729254693158938) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 765688905285664780) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124972175) (lf 3383707) (lf 945853789289201714) (lf 113810124972175)) (node (lf 1387141674337476628) (lf 9297996782744185028662) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1522266157846528083) (lf 141303620124714) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538359) (lf 801718802353127438) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738724379) (lf 6198808653873847435288) (lf 7305712387385840779306) (lf 50031738724379)) (node (lf 67623924949035) (lf 9372063002007264231514) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885001) (lf 16509747233) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 765694402843820052) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12081004709) (lf 9297996768450533867548) (lf 130855172161606) (lf 12081004709)) (node (lf 516153) (lf 1157518572252381198) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 84671522357256) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 84672461881366) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293829) (lf 3391835) (lf 9224119719063502241818) (lf 22541129293829)) (node (lf 105015105904783) (lf 7895990184446622285868) (lf 105015105904783) (lf 105015105904783)) (node (lf 120960239378572) (lf 1157562553523453978) (lf 120960239378572) (lf 120960239378572)) (node (lf 140203773452463) (lf 738675010679554060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82209907429036952849055752) (lf 7895909104260166680592) (lf 1126010968523882570) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 9298239977124063477814) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960776315090) (lf 134152364376097) (lf 120960776315090) (lf 120960776315090)) (node (lf 2039929) (lf 891802895702867982) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 9371765728147973521432) (lf 9076707904856236048426) (lf 15944730714125)) (node (lf 138001260109995) (lf 1157507576733286408) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357895706) (lf 1157562559697469558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 1343508) (lf 1056893) (lf 1056893))) (node (node (lf 31338833174537) (lf 6715371534432717832222) (lf 9224444004624952574026) (lf 31338833174537)) (node (lf 1450145) (lf 1125988427059118094) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 6272640657369000624136) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 6272640665065582018582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 9224263834251578359834) (lf 110512261177481)) (node (lf 3288670225) (lf 7896044228741662457902) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 1157518573862993958) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 93467883945996) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645284720644) (lf 7822176171160722800656) (lf 7305676356389798494246) (lf 10182981059645284720644)) (node (lf 135802505322647) (lf 8855419042361449857082) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 134153707462726) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 6567806580245934718990) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915351) (lf 7526983236581629083676) (lf 108863597101106) (lf 52228882915351)) (node (lf 8389107757) (lf 725157614727577612) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 6124958618387998687240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 1107978974740693012) (lf 3326211) (lf 3326211))) (node (node (lf 6789194545579406164104) (lf 6863008537417445982238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 16375881748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 8781451894593591590920) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 7453286328980669349910) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112160656195725) (lf 3449251) (lf 11141414950) (lf 112160656195725)) (node (lf 168228903354419) (lf 9150548926545760272430) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 1157560355305472038) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 8781559983183671934988) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419859607) (lf 7896044212248988041232) (lf 111061815083046) (lf 963870386419859607)) (node (lf 12416639157) (lf 9371909873022863589454) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1126010968322555978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372076526007534436538) (lf 8781541969884674048014) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8191210140627843104910) (lf 7895990175650529263644) (lf 137450899849266) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 10805673996) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 9126969352) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 1071967769371164692) (lf 3326223) (lf 3326223))) (node (node (lf 33538124898317) (lf 9150422816960100646942) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973286921) (lf 1157540563022135318) (lf 5973286921) (lf 5973286921)) (node (lf 16712081577) (lf 135249057988616) (lf 16712081577) (lf 16712081577)) (node (lf 3473729) (lf 115458787917846) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1237129) (lf 3195219) (lf 134151425703962) (lf 1237129)) (node (lf 61026049810447) (lf 9372080983420424912926) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 909815645750247450) (lf 1679437) (lf 1679437)) (node (lf 1648386740367253550) (lf 945832893064839180) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113811198828687) (lf 3539327) (lf 1107983375874834482) (lf 113811198828687)) (node (lf 134702322573477) (lf 8043708257722201391158) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 1157562554597195818) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310421719) (lf 1125977980355641358) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1270064576834273307) (lf 6198817661073102192664) (lf 8781451913285289263146) (lf 1270064576834273307)) (node (lf 103916399648939) (lf 88520216551438) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278219) (lf 16778535034) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578824415) (lf 1071939182068416532) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1324087980348211239) (lf 7600977378459460927516) (lf 9076870049835984470086) (lf 1324087980348211239)) (node (lf 1564861) (lf 1157533965415399438) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9224065665972369047560) (lf 17114587351) (lf 17114587351)) (node (lf 3244315) (lf 9224065673668950442006) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 8781415875692177211418) (lf 40133852274697)) (node (lf 131404458745999) (lf 7600977387255553949740) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 108862658322502) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762366017710) (lf 84671790792716) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 97316510998665) (lf 6641539514444890226704) (lf 1108000968060878930) (lf 97316510998665)) (node (lf 101717107957911) (lf 9372080996614564446262) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1107983375673507890) (lf 1761367) (lf 1761367)) (node (lf 1693423836756377656) (lf 1071946880798015502) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 51129237069837) (lf 8043618169236979400728) (lf 9076743933653255077930) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 765700456466169864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 6124949611188743929864) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 801731996492808212) (lf 2105597) (lf 2105597))) (node (node (lf 97318121824421) (lf 7527046288075924013086) (lf 16376283218) (lf 97318121824421)) (node (lf 5704884297) (lf 141297579147284) (lf 5704884297) (lf 5704884297)) (node (lf 1826977) (lf 1098969577670623240) (lf 1826977) (lf 1826977)) (node (lf 3408169) (lf 9076545764274534137878) (lf 3408169) (lf 3408169)))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 16375824410) (lf 24740957921293)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 1157533967026012198) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 7453286323483111211020) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 7895981161854204739600) (lf 7305712385186817523750) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 9372026955618059157562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1157560357452955718) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936633724986) (lf 9076563774274997141518) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 34636696838159) (lf 8043492070646436053020) (lf 111062620389426) (lf 34636696838159)) (node (lf 12685107357) (lf 1157507577001721868) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 7453124191697502322696) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 945853783786012692) (lf 3482023) (lf 3482023))) (node (node (lf 163830319906859) (lf 8043600158137004769310) (lf 163830319906859) (lf 163830319906859)) (node (lf 179226167328839) (lf 137447611514900) (lf 179226167328839) (lf 179226167328839)) (node (lf 2023655) (lf 108860778528776) (lf 2023655) (lf 2023655)) (node (lf 3277107) (lf 9076599807470062682134) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171471) (lf 3187075) (lf 1125991177314582566) (lf 1171471)) (node (lf 133602945179827) (lf 9298140893534214635566) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 801734202965245994) (lf 14027448525) (lf 14027448525)) (node (lf 1117027414004367540) (lf 9224317869750525509644) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84626873552489231146975240) (lf 7822320286348798918672) (lf 9224281855247157641254) (lf 84626873552489231146975240)) (node (lf 12416622761) (lf 9371927887421373104206) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 1157555960211685458) (lf 8120901717) (lf 8120901717)) (node (lf 1711438235534327868) (lf 111060204470286) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 270365) (lf 6863008536317934354460) (lf 1108019660698075186) (lf 270365)) (node (lf 8523341871) (lf 1107974028415385612) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1125974681820758024) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 14093533204) (lf 3457297) (lf 3457297))) (node (node (lf 103915460059301) (lf 7896107270340352737310) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399305) (lf 134150485188630) (lf 14027399305) (lf 14027399305)) (node (lf 136355549855912) (lf 1108019657879502856) (lf 136355549855912) (lf 136355549855912)) (node (lf 3178821) (lf 16375791638) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1368207) (lf 3342675) (lf 6567788572444494970906) (lf 1368207)) (node (lf 91277957943850287122137102) (lf 8043618178033072422952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688525) (lf 10805788698) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192090831) (lf 1125976880844013580) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 7600743184681767469072) (lf 1071965573972082758) (lf 26939175854093)) (node (lf 1098981675520925874) (lf 9371873831031705026614) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 133055269994707) (lf 945853783786012705) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204310192311) (lf 9224047654872394416142) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120409073885339) (lf 7822176175558769311768) (lf 7748524317148222898218) (lf 120409073885339)) (node (lf 138001394393259) (lf 137449759055994) (lf 138001394393259) (lf 138001394393259)) (node (lf 52232909905947) (lf 1157560360137310318) (lf 52232909905947) (lf 52232909905947)) (node (lf 140203773386943) (lf 1071941381091704852) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100617059377319) (lf 8043735265026314502172) (lf 9224480031222948347974) (lf 100617059377319)) (node (lf 2105535) (lf 1157540562485264398) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 891802895300214792) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 891802896239738902) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143287027277828) (lf 3490145) (lf 97866870046746) (lf 9740205143287027277828)) (node (lf 8781505959783715651726) (lf 9372026947921477763116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556239) (lf 1343649) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372022478413690945710) (lf 765702106002046988) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7674638256168252850312) (lf 7526983229984559317008) (lf 16510124150) (lf 7674638256168252850312)) (node (lf 105015642841255) (lf 8043708259921224646714) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003847) (lf 909835987185123398) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130745) (lf 6567788565847425204238) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736230924) (lf 9372026936926361485336) (lf 137450362978346) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 909815644542287880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003676356819) (lf 7748263089678137262088) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 1107976775717404692) (lf 3195139) (lf 3195139))) (node (node (lf 12416524455) (lf 7600842271570151194654) (lf 9224480037820018114642) (lf 12416524455)) (node (lf 5704851461) (lf 93469293232148) (lf 5704851461) (lf 5704851461)) (node (lf 1810593) (lf 7453250292487068925960) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9887652997286160605188) (lf 3211639) (lf 9076870025646728658970) (lf 9887652997286160605188)) (node (lf 11879686289) (lf 9371864819434403758126) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1157540564095877158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846315699) (lf 9076599801972504543244) (lf 16846315699) (lf 16846315699))) (node (node (lf 1252047977422454807) (lf 8043564121643404345360) (lf 9224173768856100552742) (lf 1252047977422454807)) (node (lf 3825655833) (lf 9371927886321861476428) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1157540566511796298) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791611) (lf 97866064740366) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 86441664369572614550798350) (lf 9371657643955939688476) (lf 9224281861844227407922) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 765700456734605324) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 9076437670186895654920) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 1107983372787269652) (lf 3178761) (lf 3178761))) (node (node (lf 129204361732267) (lf 9371765731446508404766) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023109831) (lf 1157516373765963798) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 9224263824355973709832) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 8781541974282720559126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43433863667727) (lf 3342715) (lf 945849391242690602) (lf 43433863667727)) (node (lf 133053122248883) (lf 9372062977818008420398) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 1157536166317735978) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 137448349712396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 828750302635278472) (lf 9371864802941729341456) (lf 16375922726) (lf 828750302635278472)) (node (lf 16711622809) (lf 9372081009808703979598) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 1157560358258262098) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 16375726094) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 9371765730346996776988) (lf 8781560015069509140550) (lf 1319069)) (node (lf 12819325087) (lf 141296773791758) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 82472499068936) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 16509747220) (lf 3277077) (lf 3277077))) (node (node (lf 103915460010125) (lf 7896134291938117009438) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486237360290627659) (lf 1157560354231730198) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846282987) (lf 7305550241306580729868) (lf 16846282987) (lf 16846282987)) (node (lf 3227975) (lf 9076870023447705403414) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 872488965) (lf 3244363) (lf 765702106941571098) (lf 872488965)) (node (lf 846773498580074636) (lf 8043735266125826129950) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 1157516374034399258) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 675616911396077580) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671497359) (lf 3506557) (lf 1125993376337838122) (lf 10671497359)) (node (lf 33538661834773) (lf 7527109351664846848054) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948497) (lf 1071950180607967274) (lf 16174948497) (lf 16174948497)) (node (lf 1684412239320891446) (lf 1126034056657453068) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1269787) (lf 9372026932528314974224) (lf 1108019659892768806) (lf 1269787)) (node (lf 34638576050203) (lf 9372026971011221946454) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 17248927854) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728959) (lf 1108019658282156046) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 98967590600869) (lf 8043618171436002656284) (lf 8781596043866528170054) (lf 98967590600869)) (node (lf 12819226783) (lf 747686058359308302) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 6125012661583527231496) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 1126035154961088532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 891803995751956616) (lf 3473751) (lf 8781397861293667696666) (lf 891803995751956616)) (node (lf 105015105904807) (lf 9372026945722454507560) (lf 105015105904807) (lf 105015105904807)) (node (lf 120960239378634) (lf 1107974029354909722) (lf 120960239378634) (lf 120960239378634)) (node (lf 132507191861423) (lf 82472767504396) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907356971112272592904) (lf 6862891436130552741904) (lf 13557334090) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 9371909859828724056118) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429731860) (lf 11946696754) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9150697582724241866934) (lf 747687707626749966) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119859250954395) (lf 9371729699350954491928) (lf 111062083518506) (lf 119859250954395)) (node (lf 138001528610987) (lf 88519813005320) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694811) (lf 137455329353850) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881518900173848766) (lf 108862657576980) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1035927981531660455) (lf 9371927859933582409756) (lf 137452510462026) (lf 1035927981531660455)) (node (lf 1515697) (lf 134151224279054) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 134151425556488) (lf 1056857) (lf 1056857)) (node (lf 3522847) (lf 134151425671190) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490135177) (lf 3260783) (lf 8781541976481743814682) (lf 13490135177)) (node (lf 7583703087) (lf 9150404811357684154414) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 135250937389174) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 91268860657676) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801187861) (lf 9150296708473952649232) (lf 137455329378426) (lf 46732801187861)) (node (lf 135801968418967) (lf 8043744288718243676218) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 17248600134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 1098969578073276430) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1302559) (lf 6715326497336932417564) (lf 9224480015829785559082) (lf 1302559)) (node (lf 4094074909) (lf 1157555955245629448) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 9224002615577585745928) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 945849385739436052) (lf 3285391) (lf 3285391))) (node (node (lf 12416524453) (lf 9297942726354516951070) (lf 16779214970) (lf 12416524453)) (node (lf 696325) (lf 115459526115348) (lf 696325) (lf 696325)) (node (lf 1712289) (lf 9224137723566407106568) (lf 1712289) (lf 1712289)) (node (lf 3375405) (lf 9076563778673043652630) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 891803996690890790) (lf 112711552868493)) (node (lf 1466419) (lf 9298086850338686091310) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 134151559979046) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 9076689873965052117004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429708439) (lf 7896026197850478526480) (lf 9076689888258703278118) (lf 14429708439)) (node (lf 3825541145) (lf 8855401038958056620110) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 134153975898186) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501002938) (lf 7453376396575170412558) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7010483411371519295630) (lf 6862972507520915324956) (lf 130853829984306) (lf 7010483411371519295630)) (node (lf 4228341815) (lf 945844441829752844) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 765686706262409224) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 134153706717204) (lf 3211535) (lf 3211535))) (node (node (lf 128655344124075) (lf 7896044219945569435678) (lf 128655344124075) (lf 128655344124075)) (node (lf 1646665) (lf 891801246972297238) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 115457848393736) (lf 16175128777) (lf 16175128777)) (node (lf 3375425) (lf 1098989369819742230) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 106501) (lf 3359055) (lf 945846092036718618) (lf 106501)) (node (lf 34637770743847) (lf 9298140884738121613342) (lf 34637770743847) (lf 34637770743847)) (node (lf 128656686547147) (lf 1157522971104264218) (lf 128656686547147) (lf 128656686547147)) (node (lf 69826572574767) (lf 801717702841499660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745353871) (lf 3441023) (lf 11946721330) (lf 11745353871)) (node (lf 101716973740197) (lf 9371846809433940754486) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823237144659) (lf 1107978977626996778) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672215) (lf 891790796242714638) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 6862891440528599253016) (lf 7453286339975785627690) (lf 50031738740763)) (node (lf 67623924949019) (lf 9372063014101892137072) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 16510099574) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 801723200399654932) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 9371783744745506291740) (lf 16376184902) (lf 1368103)) (node (lf 516145) (lf 801729253887852558) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 8781343808202534502408) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 8781343815899115896854) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338245) (lf 3490139) (lf 6567806586843004485658) (lf 40133315338245)) (node (lf 131404458746027) (lf 9371765739143089799212) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 91270472278054) (lf 1695823) (lf 1695823)) (node (lf 131407143362735) (lf 6125012663782550487052) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 79724190736521) (lf 8043483056850111528976) (lf 14094205010) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 9372026953419035902006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154915848402) (lf 134152365285426) (lf 134154915848402) (lf 134154915848402)) (node (lf 1693423836756623416) (lf 909817294212382734) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 33537051025429) (lf 7527109335172172431384) (lf 9224281857446180896810) (lf 33537051025429)) (node (lf 138001260109979) (lf 725164211529007112) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584816600607743361050) (lf 630578715964833800) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1056889) (lf 16375906324) (lf 1056889) (lf 1056889))) (node (node (lf 1333096279248805926) (lf 6862945487022662680606) (lf 1108019662308687946) (lf 1333096279248805926)) (node (lf 2105521) (lf 1157562552718147598) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 6567788562548890320904) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 6567788570245471715350) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 111061009776666) (lf 110512261243017)) (node (lf 7583703081) (lf 8043618181331607306286) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 801732003941990438) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1098971776962347020) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645553156100) (lf 6420241635954756255760) (lf 93469628776486) (lf 10182981059645553156100)) (node (lf 7010591510958326464662) (lf 9150566947541339553850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 141303620354118) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104186) (lf 7453250295785603809294) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 34636696870927) (lf 7600770212876601507868) (lf 8781541989675883348018) (lf 34636696870927)) (node (lf 8389107741) (lf 1157503178955145228) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 6272532570977943535624) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 1125993373518610452) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 7379517371482252951582) (lf 1400875) (lf 1400875)) (node (lf 1468220762757857351) (lf 135250735710228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990891) (lf 9076599799773481287688) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 97866601611286) (lf 3522863) (lf 3522863)))) (node (node (node (lf 112161729937549) (lf 3473785) (lf 1071947981786038310) (lf 112161729937549)) (node (lf 168229171789875) (lf 9298122879135705120814) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 1125991174495322145) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 1098989369148653580) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 8043618164838932889616) (lf 8781559997477323096102) (lf 1253401)) (node (lf 12416639145) (lf 8855419053356566134862) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 1126010966175072330) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1098987170259582990) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 8043564128240474112028) (lf 1099009162908385330) (lf 8191210140627843072142)) (node (lf 4228309023) (lf 17248124940) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1071931485487005704) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 134153975185428) (lf 3375377) (lf 3375377))) (node (node (lf 1351112876781576204) (lf 9297996769550045495326) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027399367) (lf 10805755926) (lf 14027399367) (lf 14027399367)) (node (lf 16174882985) (lf 137448081276936) (lf 16174882985) (lf 16174882985)) (node (lf 3506497) (lf 8781596017478249103382) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1368201) (lf 3227987) (lf 1107975678622351386) (lf 1368201)) (node (lf 34637770711055) (lf 7600842277067709333544) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 1157536165243994138) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648379043718479918) (lf 9395404812) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927837191354318991) (lf 5756068777307456864272) (lf 1125997774384349234) (lf 927837191354318991)) (node (lf 134702591025317) (lf 8855364996966898057270) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361377491) (lf 891810593559330866) (lf 133605361377491) (lf 133605361377491)) (node (lf 135805995245751) (lf 738672811790483470) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1270064576834289691) (lf 6420178589958019465240) (lf 9076599818465178959914) (lf 1270064576834289691)) (node (lf 103916399648923) (lf 10805583892) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978131) (lf 17249026170) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578824383) (lf 134150485098516) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 161631296618535) (lf 7896125283639350624284) (lf 9224444002425929318470) (lf 161631296618535)) (node (lf 1564857) (lf 909815644944941070) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 747687707224096776) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 747687708163620886) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 1098971777901871130) (lf 40134926016521)) (node (lf 7010555477762724118670) (lf 9371864818334892130348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 141300533067846) (lf 52232104534087) (lf 52232104534087)) (node (lf 8855513644349823500462) (lf 8781343810401557757964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697043081) (lf 6715326490739862650896) (lf 1126015366570393682) (lf 114908697043081)) (node (lf 135802102669491) (lf 8043681238323460374586) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 1157560356110778418) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130805) (lf 134151425605646) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237020685) (lf 7822320290746845429784) (lf 130853293113386) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 801729253485199368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 6567671468958578475016) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 891803990382395412) (lf 2105593) (lf 2105593))) (node (node (lf 101716168335525) (lf 8043555122140730982430) (lf 135254024044626) (lf 101716168335525)) (node (lf 630857) (lf 11007172628) (lf 630857) (lf 630857)) (node (lf 1810649) (lf 9076545756577952743432) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 9224119716864478986262) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 135250265948186) (lf 42333143965709)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 909818394999078950) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577880275) (lf 97865930522636) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 7379481334988652527632) (lf 97867675353126) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 9371864833728054919240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 1126008769299300422) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140459) (lf 9224137726864941989902) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52228882882575) (lf 8855148809891132719132) (lf 8781560004074392862770) (lf 52228882882575)) (node (lf 16980091067) (lf 725164211797442572) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 78074452492296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 11945787412) (lf 3514795) (lf 3514795))) (node (node (lf 163831125213227) (lf 8855256897381701435422) (lf 163831125213227) (lf 163831125213227)) (node (lf 118211393167559) (lf 725164212468531222) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 8781541966586139164680) (lf 1892551) (lf 1892551)) (node (lf 3309875) (lf 9224173760060007530518) (lf 3309875) (lf 3309875)))) (node (node (node (lf 25840603766799) (lf 3219847) (lf 801734203166572586) (lf 25840603766799)) (node (lf 133603213615283) (lf 9371927869829187059758) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 1157522972178006058) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982617780) (lf 130851279847436) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107210772) (lf 7896107262643771342864) (lf 115459861659686) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 9298239990318203011150) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 134154512769106) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 115458251046926) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7527091322972686172188) (lf 9224480020227832070194) (lf 270361)) (node (lf 8523341855) (lf 1125988426924900364) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 738672811387830280) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 1126015363751493652) (lf 3490065) (lf 3490065))) (node (node (lf 95119232770189) (lf 8043681222930297585694) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819656) (lf 134150485975062) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131956832010408) (lf 1126034056389017608) (lf 131956832010408) (lf 131956832010408)) (node (lf 3342661) (lf 135249997512726) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1630351) (lf 3391829) (lf 7305658335394219212826) (lf 1630351)) (node (lf 97318524510375) (lf 7822320299542938452008) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448781) (lf 17248239642) (lf 5436448781) (lf 5436448781)) (node (lf 132507192090799) (lf 6124994649384040972300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 26939175854089) (lf 7822104113566684741648) (lf 134153707487302) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 8043744286519220420662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133055538430163) (lf 945853789087875122) (lf 133055538430163) (lf 133055538430163)) (node (lf 135805189939383) (lf 738675010813771790) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120409073901723) (lf 7527046284777389129752) (lf 108863060230186) (lf 120409073901723)) (node (lf 105015911276715) (lf 725156514947497992) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1157562559160598638) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099734106334) (lf 1125984577425457172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745435815) (lf 8043744272225569259548) (lf 115462277578826) (lf 11745435815)) (node (lf 1548473) (lf 10805690382) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 909817293809729544) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 909817294749253654) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152083120300036) (lf 3514795) (lf 8781451904489196240922) (lf 9740205152083120300036)) (node (lf 8781505959783715618958) (lf 7600869301964008489006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 2105508) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 891802895568650252) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 7600770206279531741200) (lf 16778559610) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 8855364999165921312826) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 1157536168196784198) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114393) (lf 7305658328797149446158) (lf 16712114393) (lf 16712114393))) (node (node (lf 121506572230797) (lf 9372080980121890029592) (lf 1099009162371514410) (lf 121506572230797)) (node (lf 4094124085) (lf 945844441561317384) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 76974940848136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 1125991174495322132) (lf 3219847) (lf 3219847))) (node (node (lf 11342766217) (lf 7895990176750040891422) (lf 16376512622) (lf 11342766217)) (node (lf 598021) (lf 141298653020180) (lf 598021) (lf 598021)) (node (lf 1777873) (lf 93467615510536) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 7748398205363540017174) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9887797112474236461060) (lf 3252619) (lf 1108019659087462426) (lf 9887797112474236461060)) (node (lf 16174686381) (lf 7822347324439237607470) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 11141390374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 9224173754562449391628) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047979033067543) (lf 8855220860888101011472) (lf 7453376409769309945894) (lf 1252047979033067543)) (node (lf 8120639543) (lf 9372026965513663807564) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 13557309514) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578660539) (lf 8781451897892126474254) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550765582) (lf 6862945485923151052828) (lf 115460666966066) (lf 86441664369572614550765582)) (node (lf 12684992669) (lf 801729253753634828) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 9224011622776840503304) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 1125997771565187092) (lf 3211529) (lf 3211529))) (node (node (lf 129205167038635) (lf 7379535385880762466334) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430101703) (lf 765700457405693974) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 111059801817096) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 1098987170796453910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1215997190170869775) (lf 3391869) (lf 11409850410) (lf 1215997190170869775)) (node (lf 133053390684339) (lf 9372080992216517935150) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 945849391041364010) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 1099009160358248460) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972865490711134344) (lf 7896134284241535614992) (lf 135251071254566) (lf 972865490711134344)) (node (lf 1531963) (lf 9372026969911710318676) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1157562557281550418) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 135249460641806) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319065) (lf 7527109337371195686940) (lf 1098989373040967750) (lf 1319065)) (node (lf 17114325179) (lf 1157507577135939598) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 8781325793804024987656) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 16778215444) (lf 3211543) (lf 3211543))) (node (node (lf 846773498580123812) (lf 8043708244528061857822) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 181424653697099) (lf 1125988427595989014) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040943819) (lf 7453124193896525578252) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 9224443976037650251798) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1409359877) (lf 3260747) (lf 801730903960600602) (lf 1409359877)) (node (lf 1433647) (lf 8043744273325080887326) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 765700457674129434) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 90169348882444) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3539325) (lf 891810593760657458) (lf 11745239183)) (node (lf 1387141674337476658) (lf 7896044233139708969014) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1728595) (lf 1157555957527330858) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 9224479999337111142412) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 32437673631771) (lf 9372080975723843518480) (lf 1126034058402283558) (lf 32437673631771)) (node (lf 67624193450027) (lf 9298239996915272777818) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885013) (lf 1999009) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227999) (lf 9224480000436622770190) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11544101029) (lf 8855274910680699322396) (lf 1098993771087544390) (lf 11544101029)) (node (lf 17114325167) (lf 1157516373229092878) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 6272586614173472079880) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 738675011350642710) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3539287) (lf 1098969578878582810) (lf 1122313)) (node (lf 96218744414351) (lf 9372080988917983051816) (lf 96218744414351) (lf 96218744414351)) (node (lf 990906280989769868) (lf 1157560354500165658) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773485231) (lf 8781325796003048243212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82209907429036952849072140) (lf 7379400270195359711248) (lf 134153975922762) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 9298140897932261146678) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 17248436274) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957162926262) (lf 765702106136264718) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119859250970779) (lf 7896026202248525037592) (lf 8781559999676346351658) (lf 119859250970779)) (node (lf 138001528610971) (lf 141296371138568) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 141304023384186) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 111061680865300) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 9372026939125384740892) (lf 1099009164518998090) (lf 1384489)) (node (lf 1515681) (lf 1107974028549603342) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 1107975677414391816) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 1107975678353915926) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490266249) (lf 3285391) (lf 1098987171064889370) (lf 13490266249)) (node (lf 3288702993) (lf 9371765740242601426990) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 137449960644730) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194289) (lf 9224119711366920847372) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182836931263069331460) (lf 9297870661063897497616) (lf 1126035157779693686) (lf 10182836931263069331460)) (node (lf 105015642742935) (lf 9298122885732774887482) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 1071965573770756166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 9076545759876487626766) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 17044242358287) (lf 6862900449926877265948) (lf 7453376416366379712562) (lf 17044242358287)) (node (lf 8389107765) (lf 1107974028146950152) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 5682236760618164142088) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 11408850964) (lf 3293443) (lf 3293443))) (node (node (lf 11342749833) (lf 9371729702649489375262) (lf 137455463252086) (lf 11342749833)) (node (lf 1459212463857270788) (lf 1318932) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 9445732885817342951584) (lf 7453286321284087955464) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 9224137731262988501014) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552966797) (lf 3408249) (lf 909818395200405542) (lf 112711552966797)) (node (lf 32439284441139) (lf 9371873826633658515502) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 141303620091942) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 9224263826554996965388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782210711) (lf 9150404794865009737744) (lf 9224263840848648126502) (lf 118209782210711)) (node (lf 8120639529) (lf 9150548944137946316878) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 1107996569813041226) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034554964132026) (lf 7748524301755060109326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191075032088930599054) (lf 7527055294175667142684) (lf 16376021042) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 945832896219463692) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 909801896485748744) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 1126008766681628692) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 8043618172535514284062) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 1157533965952270358) (lf 4899528713) (lf 4899528713)) (node (lf 15503794345) (lf 130851011411976) (lf 15503794345) (lf 15503794345)) (node (lf 3408193) (lf 9076707893861119770646) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 172037) (lf 3457359) (lf 11007115290) (lf 172037)) (node (lf 25841409253391) (lf 9371927861033094037534) (lf 25841409253391) (lf 25841409253391)) (node (lf 128657491853515) (lf 891801247240732698) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129856700463) (lf 891789696731086860) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13892837519) (lf 3473791) (lf 1071954578855804978) (lf 13892837519)) (node (lf 103915996995749) (lf 9371864823832450269238) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823505580115) (lf 1157560355573907498) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672183) (lf 9529622542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270046982769180699) (lf 7526974227183351070744) (lf 7748434245155675324458) (lf 1270046982769180699)) (node (lf 67623924883483) (lf 9372081028500401651824) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711884953) (lf 16509837430) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889967) (lf 891795194289242132) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 30239724216359) (lf 7527172387765978988572) (lf 135253218738246) (lf 30239724216359)) (node (lf 466993) (lf 1157522970298957838) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 1098962980600758280) (lf 14967070879) (lf 14967070879)) (node (lf 3162395) (lf 1098962981540282390) (lf 3162395) (lf 3162395)))) (node (node (node (lf 22541666164741) (lf 3539291) (lf 7305676349792728727578) (lf 22541666164741)) (node (lf 131403384971407) (lf 8043618180232095678508) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 93469495533610) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 6272586616372495335436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 97316511015053) (lf 6346391609265000529936) (lf 1071972171041849426) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 9298276005921082507318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184283858) (lf 134152365023282) (lf 134155184283858) (lf 134155184283858)) (node (lf 13872528070710259286072) (lf 945846091231412238) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 51129237069845) (lf 7822257240352062128152) (lf 115460130095146) (lf 51129237069845)) (node (lf 138001260044443) (lf 90170759118856) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 5534653800828964536328) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 135250937036820) (lf 1056881) (lf 1056881))) (node (node (lf 10920724719606218145800) (lf 8043537107742221467678) (lf 9224480033421971603530) (lf 10920724719606218145800)) (node (lf 2105505) (lf 88520752545812) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 91268592222216) (lf 1827025) (lf 1827025)) (node (lf 3326247) (lf 91269531746326) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 115459056353306) (lf 900812294652559497)) (node (lf 7583703057) (lf 8855274920576303972398) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 1157522971909570598) (lf 131406606491851) (lf 131406606491851)) (node (lf 16443662547) (lf 9224137725765430362124) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 7379472327789397770256) (lf 9076563787469136674854) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9298140900131284402234) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1107994370789785670) (lf 119311441748119) (lf 119311441748119)) (node (lf 13946306041455445753914) (lf 93468018163726) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 52228882915343) (lf 7822131141761518780444) (lf 9224263847445717893170) (lf 52228882915343)) (node (lf 12685107381) (lf 88520081440780) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 6567680476157833232392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 891810587452260372) (lf 3416479) (lf 3416479))) (node (node (lf 32438747504683) (lf 7527091324072197799966) (lf 32438747504683) (lf 32438747504683)) (node (lf 179225630408775) (lf 137447141023764) (lf 179225630408775) (lf 179225630408775)) (node (lf 16242262246) (lf 9224173752363426136072) (lf 16242262246) (lf 16242262246)) (node (lf 3195187) (lf 8781451902290172985366) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112161730035853) (lf 3506553) (lf 134151560003622) (lf 112161730035853)) (node (lf 168229171806259) (lf 9371909855430677545006) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 1125991177113255974) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863572) (lf 115458116829196) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13745439023113) (lf 7527172381168909221904) (lf 1098989370893484070) (lf 13745439023113)) (node (lf 12416639129) (lf 9150566958536455831630) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 1157562556744679498) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 9076689875064563744782) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1318945) (lf 6862999529118679597084) (lf 9076870038840868192306) (lf 1318945)) (node (lf 8523341879) (lf 1071945231396356108) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 134149545558024) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 1107996566926999572) (lf 3408145) (lf 3408145))) (node (node (lf 97318390292645) (lf 9371783745845017919518) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 17248206870) (lf 14564270279) (lf 14564270279)) (node (lf 16711753897) (lf 1099009160089813000) (lf 16711753897) (lf 16711753897)) (node (lf 3522881) (lf 1098993767866318870) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1630345) (lf 3277139) (lf 1125990077131866138) (lf 1630345)) (node (lf 61026049777679) (lf 7896026211044618059816) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241755211) (lf 945844442769276954) (lf 6241755211) (lf 6241755211)) (node (lf 1648386740299874350) (lf 1071933684510261260) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 909835987386449990) (lf 1187857)) (node (lf 134702859460773) (lf 9150512902146787754038) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970954121427) (lf 1157533967831318578) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310323415) (lf 7305586271203111387150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 102815008792731) (lf 6862900447727854010392) (lf 9224173771055123808298) (lf 102815008792731)) (node (lf 138001394393267) (lf 2105377) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 141303620681838) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578693311) (lf 90170288455700) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 161631833489447) (lf 9371864809538799108124) (lf 1108019662040252486) (lf 161631833489447)) (node (lf 1564849) (lf 1157536164438687758) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 765702105733611528) (lf 17114587343) (lf 17114587343)) (node (lf 3293467) (lf 765702106673135638) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 9076563780872066908186) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 9371873825534146887724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556295) (lf 111061681578058) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762365821102) (lf 1098962980869193740) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6493974569610265067656) (lf 6862900443329807499280) (lf 15973253230) (lf 6493974569610265067656)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1125997774183022642) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554777) (lf 1107975677817045006) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 9371864807339775852568) (lf 16375955498) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 891801246032773128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 7305541231908302716936) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 11140382740) (lf 2105585) (lf 2105585))) (node (node (lf 11342766245) (lf 6862972508620426952734) (lf 137453047332946) (lf 11342766245)) (node (lf 5167980549) (lf 91270269943828) (lf 5167980549) (lf 5167980549)) (node (lf 1810641) (lf 9224119709167897591816) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 6567806584643981230102) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 137449289236506) (lf 42334217707533)) (node (lf 16174686383) (lf 7600959373956556062766) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 1157536166049300518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 8781451896792614846476) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 7527055287578597376016) (lf 8781451911086266007590) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 9372026963314640552008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 1157562556476244038) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067163867) (lf 7305712371992677990414) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664234464075638292494) (lf 9150296715071022415900) (lf 1098989371698790450) (lf 86441664234464075638292494)) (node (lf 12685058221) (lf 1157509776025010188) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 8781289765007005958152) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1071954575231434772) (lf 3547567) (lf 3547567))) (node (node (lf 163831125229611) (lf 9150404802561591132190) (lf 163831125229611) (lf 163831125229611)) (node (lf 13893181639) (lf 1157509776696098838) (lf 13893181639) (lf 13893181639)) (node (lf 1892519) (lf 1098987169856929800) (lf 1892519) (lf 1892519)) (node (lf 3326259) (lf 7453376400973216923670) (lf 3326259) (lf 3326259)))) (node (node (node (lf 43432789811215) (lf 3244411) (lf 891806195714146346) (lf 43432789811215)) (node (lf 133603213631667) (lf 9298239972726016966702) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948559) (lf 891806195512819754) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 16375709708) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 7600977371862391160848) (lf 9224317884044176670758) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 9372026966613175435342) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 141303620452434) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 1098993767329447950) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270353) (lf 7896026204447548293148) (lf 7748542346939895201862) (lf 270353)) (node (lf 12819325111) (lf 1125976881314611212) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 6272568599774962565128) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 15972810772) (lf 3522833) (lf 3522833))) (node (node (lf 103915460059277) (lf 7600977379558972555294) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 141303619960854) (lf 1663051) (lf 1663051)) (node (lf 136354878521512) (lf 9224479997138087886856) (lf 136354878521512) (lf 136354878521512)) (node (lf 3162439) (lf 137449020801046) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1368215) (lf 3424597) (lf 7453232287984164061210) (lf 1368215)) (node (lf 97318524510351) (lf 9371864816135868874792) (lf 97318524510351) (lf 97318524510351)) (node (lf 6241755149) (lf 1071945232335880218) (lf 6241755149) (lf 6241755149)) (node (lf 140203907735783) (lf 7305586270103599759372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898505) (lf 5829873768000938803216) (lf 1107994370991112262) (lf 44531361898505)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 945853786940391474) (lf 133055538446547) (lf 133055538446547)) (node (lf 9372063017957968363734) (lf 84671925010446) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 102265185861787) (lf 7895981166252251250712) (lf 1098987172138631210) (lf 102265185861787)) (node (lf 105015911276699) (lf 1157502079175065608) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195803) (lf 135256305745953) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099734106302) (lf 91270471270420) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12282306727) (lf 8855419025868775440412) (lf 130855440597066) (lf 12282306727)) (node (lf 1548465) (lf 17248141326) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 945846090828759048) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 945846091768283158) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083657170948) (lf 3539297) (lf 9076599809669085937690) (lf 9740205152083657170948)) (node (lf 8781505959233624260750) (lf 6863008546213539004462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 141303217422446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200722992) (lf 1125990076192342028) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 29139004497941) (lf 7895918111459421437968) (lf 1108016361223667822) (lf 29139004497941)) (node (lf 135802505322675) (lf 9298086856935755857978) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426781003799) (lf 945864784204152902) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712114361) (lf 7453232281387094294542) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282853224602) (lf 6346391615862070296604) (lf 9224443987032766529578) (lf 990895282853224602)) (node (lf 4094124077) (lf 10805641224) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 8781280757807751200776) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 801734195516096532) (lf 3227907) (lf 3227907))) (node (node (lf 97318121808009) (lf 8043564129339985739806) (lf 135255903092846) (lf 97318121808009)) (node (lf 696397) (lf 97867339808788) (lf 696397) (lf 696397)) (node (lf 2105561) (lf 8781415865796572561416) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 93468555034646) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9887797121270329483268) (lf 3277175) (lf 9224480007033692536858) (lf 9887797121270329483268)) (node (lf 11879653521) (lf 7896134300734210031662) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125265038) (lf 17248337958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 7748524300655548481548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1252047979033116695) (lf 9150368766067990708240) (lf 108862791794726) (lf 1252047979033116695)) (node (lf 3825639465) (lf 9372062994310682837068) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 13557047370) (lf 135804116066455) (lf 135804116066455)) (node (lf 138004481663163) (lf 1098976175143141390) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 87421577519247) (lf 8043537106642709839900) (lf 8781596032871411892274) (lf 87421577519247)) (node (lf 16980091053) (lf 891801246301208588) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 675614712372822024) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 909835981346619412) (lf 3293449) (lf 3293449))) (node (node (lf 102266259734699) (lf 7527109338470707314718) (lf 102266259734699) (lf 102266259734699)) (node (lf 15503843527) (lf 1157518572789252118) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 8781559980984648679432) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 9076689879462610255894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1216014782356914191) (lf 3416479) (lf 1071950180809293866) (lf 1216014782356914191)) (node (lf 133053390700723) (lf 8043618184630142189620) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 1157540564364312618) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 9076870017950147264524) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454294) (lf 8043708236831480463376) (lf 137450094542886) (lf 972878685320454294)) (node (lf 33539064487979) (lf 9298140915524447191126) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 15972810785) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 137448483930126) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 7600896313666168111132) (lf 9076707920249398837318) (lf 1319057)) (node (lf 12819292335) (lf 725164211931660302) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 1098960781577469960) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 134156391399444) (lf 3277079) (lf 3277079))) (node (node (lf 792728653582860428) (lf 8855364983772758523934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 181425459003467) (lf 1157562553255018518) (lf 181425459003467) (lf 181425459003467)) (node (lf 16040943787) (lf 78074720927756) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 1126034057328541718) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 73733) (lf 3293515) (lf 891802896508174362) (lf 73733)) (node (lf 26941189349415) (lf 8855419026968287068190) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053962173398221003) (lf 1157518573057687578) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 747674506507747340) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3359103) (lf 909824992270172210) (lf 13892722831)) (node (lf 11363464596172608782356) (lf 8043618185729653817398) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 50033618231379) (lf 134151828414506) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672243) (lf 90169483100174) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50029859676187) (lf 5829873772398985314328) (lf 9224480013630762303526) (lf 50029859676187)) (node (lf 32439015923739) (lf 9372026973210245202010) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 2105588) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 90170019987476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12080971941) (lf 9150422815860589019164) (lf 9076743949046417866822) (lf 12080971941)) (node (lf 17114325151) (lf 765700456868823054) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 6567734519353361776648) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 6125012669280108625942) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271621) (lf 3359067) (lf 9076545766473557393434) (lf 13745036271621)) (node (lf 131403384971431) (lf 7527055302971760164908) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280989769868) (lf 1125988427864424474) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452495) (lf 9224047653772882788364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82209907429036952849072136) (lf 7600761199080276983824) (lf 1107996570014367818) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 9150666024534118629430) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206611) (lf 1157555958064201778) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372058511608756486326) (lf 801730903155294222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 8043600154838469885976) (lf 1098989371161919530) (lf 1286173)) (node (lf 102816351084699) (lf 725162012505718792) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 1126035157578367094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 115459727441940) (lf 1056895) (lf 1056895))) (node (node (lf 26940786663433) (lf 9372080982320913285148) (lf 9076870052035007725642) (lf 26940786663433)) (node (lf 2105529) (lf 1157560353694859278) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 1125990075923906568) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 1125990076863430678) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 9076689881661633511450) (lf 110511187435657)) (node (lf 7583703085) (lf 7600896323561772761134) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 765703206922960934) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731607728) (lf 6567806579146423091212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10182981046451145187332) (lf 9371657637358869921808) (lf 6567806593440074252326) (lf 10182981046451145187332)) (node (lf 135802505322663) (lf 9371909862027747311674) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 1157555959406379078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727731871803) (lf 9224119712466432475150) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870935) (lf 7379409283991684235292) (lf 7748524321546269409330) (lf 34636696870935)) (node (lf 4094009373) (lf 1125988426656464904) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 738668413341253640) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 134151827439636) (lf 3318163) (lf 3318163))) (node (node (lf 11879653513) (lf 8043591150937750011934) (lf 9224480053213180903534) (lf 11879653513)) (node (lf 1630279) (lf 2105364) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 7305712376390724501526) (lf 3457325) (lf 3457325)))) (node (node (node (lf 94568470151309) (lf 3424633) (lf 945847192219435046) (lf 94568470151309)) (node (lf 1378133375436881971) (lf 8855401021365870575662) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 1107976778603741222) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 111060070252556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 9371765723749927010320) (lf 7748542329347709157414) (lf 14429905047)) (node (lf 8120639513) (lf 9298122896727891165262) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 1157560357721391178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 108861181181966) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627843104918) (lf 7600842270470639566876) (lf 135251876560946) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 1157540562351046668) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 945830694041583624) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 13556596756) (lf 3293455) (lf 3293455))) (node (node (lf 26941055131661) (lf 8855274911780210950174) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416009) (lf 1157536164975558678) (lf 5436416009) (lf 5436416009)) (node (lf 16712081609) (lf 16375676936) (lf 16712081609) (lf 16712081609)) (node (lf 3440961) (lf 9224281846451064619030) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1171593) (lf 3162451) (lf 1071946881603321882) (lf 1171593)) (node (lf 61026049810471) (lf 9372026940224896368670) (lf 61026049810471) (lf 61026049810471)) (node (lf 128657491869899) (lf 1157533966220705818) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826438094895) (lf 909804095509004300) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13892968591) (lf 3506559) (lf 134152365310002) (lf 13892968591)) (node (lf 134702859460787) (lf 7896134305132256542774) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823505596499) (lf 1125993376136511530) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775308983) (lf 134149948211214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064574955225115) (lf 8043483061248158040088) (lf 97867943788586) (lf 1270064574955225115)) (node (lf 94905178124558541550600218) (lf 9372081032898448162936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 17248993398) (lf 1794139) (lf 1794139)) (node (lf 140204578889919) (lf 10066509844) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1324087980348211239) (lf 8043681221830785957916) (lf 137452242026566) (lf 1324087980348211239)) (node (lf 96718788214909369626001440) (lf 891801246435426318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 9076491713382424199176) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 9076491721079005593622) (lf 3195163) (lf 3195163)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 93468823470106) (lf 22541666230281)) (node (lf 131404458746023) (lf 7527172396562072010796) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 141298654019626) (lf 44535523106831) (lf 44535523106831)) (node (lf 9372026984762366017742) (lf 6567734521552385032204) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697059469) (lf 6420178585559972954128) (lf 134154512793682) (lf 114908697059469)) (node (lf 101717107957927) (lf 9372062982216054931510) (lf 101717107957927) (lf 101717107957927)) (node (lf 134155184308437) (lf 141303620190258) (lf 134155184308437) (lf 134155184308437)) (node (lf 13872528070710259286072) (lf 11007016974) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537051025421) (lf 7896044216647034552344) (lf 1098993769208496170) (lf 33537051025421)) (node (lf 7010609527555859234970) (lf 747686057956655112) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 5682227753418909384712) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 137449960325140) (lf 2105599) (lf 2105599))) (node (node (lf 1333096279248805896) (lf 6862963501421172195358) (lf 130855977467986) (lf 1333096279248805896)) (node (lf 9445588753034933305504) (lf 88521021014036) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 8781397851398063046664) (lf 2105567) (lf 2105567)) (node (lf 3375401) (lf 8781397859094644441110) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1155085) (lf 3441009) (lf 130852219371546) (lf 1155085)) (node (lf 11879702701) (lf 9150422825756193669166) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 891803996489564198) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662515) (lf 7305712370893166362636) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650343447) (lf 7600833256674315042832) (lf 9224137740059081523238) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 9371927876426256826426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1107994368642302022) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 1098971777096564750) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 52231030431771) (lf 7895918118056491204636) (lf 7748542335944778924082) (lf 52231030431771)) (node (lf 12685107373) (lf 141296639574028) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 7305550239107557474312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 909824986230177812) (lf 3449251) (lf 3449251))) (node (node (lf 1342104577880981547) (lf 7896026205547059920926) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 179226167279687) (lf 137449758998548) (lf 179226167279687) (lf 179226167279687)) (node (lf 1958119) (lf 7453376393276635529224) (lf 1958119) (lf 1958119)) (node (lf 3227955) (lf 1098976175680012310) (lf 3227955) (lf 3227955)))) (node (node (node (lf 918828892453732493) (lf 3539321) (lf 1107976778805067814) (lf 918828892453732493)) (node (lf 102816619602099) (lf 8855419035764380090414) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1157562554328760358) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863540) (lf 8781596011980690964492) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 31337759301653) (lf 7600959357463881646096) (lf 9076707902657212792870) (lf 31337759301653)) (node (lf 16711622839) (lf 9298140911126400680014) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 17248698450) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227422780) (lf 9224263827654508593166) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270367) (lf 8043591149838238384156) (lf 9224443991430813040690) (lf 270367)) (node (lf 4228243487) (lf 134151224262668) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1107960283042840584) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 1126010965704917012) (lf 3440913) (lf 3440913))) (node (node (lf 97318390292621) (lf 7600959365160463040542) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 1157555956185153558) (lf 13490512009) (lf 13490512009)) (node (lf 136355549855944) (lf 9076870015751124008968) (lf 136355549855944) (lf 136355549855944)) (node (lf 3547567) (lf 130851950936086) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1237135) (lf 3293523) (lf 6272640667264605274138) (lf 1237135)) (node (lf 91277957943850287122169870) (lf 9371765736944066543656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996941) (lf 1157540563290570778) (lf 5167996941) (lf 5167996941)) (node (lf 140203907735787) (lf 134149813993484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 7526956208386795044880) (lf 13288898630) (lf 9346855575561)) (node (lf 846777897163571364) (lf 9298086854736732602422) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119861130461395) (lf 1157536166854606898) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204310323383) (lf 82472901722126) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 120407194837147) (lf 8043492068447412797464) (lf 7453376411968333201450) (lf 120407194837147)) (node (lf 103916399583387) (lf 141303216980001) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905995) (lf 1108016361022341230) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310388927) (lf 747682203089190932) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 161631833538599) (lf 9371873816738053865500) (lf 1126034060549767238) (lf 161631833538599)) (node (lf 1564833) (lf 945844441963970574) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 801730902752641032) (lf 14966972575) (lf 14966972575)) (node (lf 3326235) (lf 801730903692165142) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061028098951421956) (lf 3473761) (lf 7305712378589747757082) (lf 9740061028098951421956)) (node (lf 8781442908838841073806) (lf 9298140892434703007788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 115459728089170) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762097385646) (lf 9224065668171392303116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674638256168252850316) (lf 7379409277394614468624) (lf 1999012) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 7896134307331279798330) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 1157562555134066738) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130777) (lf 1125990076326559758) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280076) (lf 8043744270026546003992) (lf 135251339690026) (lf 85837127663781805736280076)) (node (lf 9224218816401005428890) (lf 1157533965012746248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 7453115184498247565320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1071947978161569812) (lf 3162371) (lf 3162371))) (node (node (lf 11879653543) (lf 7379481342685233922078) (lf 9224444009022999085138) (lf 11879653543)) (node (lf 696393) (lf 141298384551956) (lf 696393) (lf 696393)) (node (lf 2105565) (lf 6567806576947399835656) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 7305676347593705472022) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 1099009161297772570) (lf 42334217805837)) (node (lf 11879686313) (lf 7896125293534955274286) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 945847192018108454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 1098976175008923660) (lf 16846315731) (lf 16846315731))) (node (node (lf 1252030385236410391) (lf 7895990169053459496976) (lf 9076599816266155704358) (lf 1252030385236410391)) (node (lf 3825655849) (lf 9372081006510169096264) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 945866983227408458) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791643) (lf 7453286324582622838798) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550798358) (lf 9297870667660967264284) (lf 9076707909254282559538) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 747686058225090572) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1098956383530893320) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 134152364376084) (lf 3383707) (lf 3383707))) (node (node (lf 102816082665643) (lf 9297978755151535980574) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430052551) (lf 747686058896179222) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 9076689871766028861448) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 108861718052886) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43433863553039) (lf 3309947) (lf 909820594223661098) (lf 43433863553039)) (node (lf 102266796671155) (lf 9372026949020989390894) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448465) (lf 1157533967294447658) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 135249326424076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107194376) (lf 7896125277042280857616) (lf 130853024677926) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 9372062995410194464846) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1108000967859552338) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 130851414065166) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 8043600157037493141532) (lf 111063962566726) (lf 1319071)) (node (lf 12819325103) (lf 88520215658510) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 7453160220494521352200) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 1998868) (lf 3178773) (lf 3178773))) (node (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081294923) (lf 1107974029086474262) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549610152) (lf 639588114242846732) (lf 136355549610152) (lf 136355549610152)) (node (lf 3211591) (lf 1099009161029337110) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1630359) (lf 3359063) (lf 7748380193164053757978) (lf 1630359)) (node (lf 131403519221931) (lf 7896134297435675148328) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082829) (lf 1157555956453589018) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 7453160222693544607756) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361882121) (lf 6198808649475800924176) (lf 1126008769500627014) (lf 44531361882121)) (node (lf 31339772796967) (lf 9150548930943806783542) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1157540564901183538) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 8781343811501069385742) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119857371906203) (lf 6862972505321892069400) (lf 9076689890457726533674) (lf 119857371906203)) (node (lf 138001528610995) (lf 725157614459142152) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694859) (lf 135256305836150) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099733975230) (lf 93469494558740) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282355879) (lf 9150566931048665137180) (lf 16376217674) (lf 12282355879)) (node (lf 1548449) (lf 1071945231530573838) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 11006967816) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 11007082518) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342585993) (lf 3211631) (lf 9224173762259030786074) (lf 11342585993)) (node (lf 3288719405) (lf 7600878309163263246382) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 16375906337) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323012656) (lf 6567788564747913576460) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46731190542357) (lf 8043492064049366286352) (lf 1126030759733182574) (lf 46731190542357)) (node (lf 100617327796375) (lf 9371873833230728282170) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 1157540566243360838) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 91268994875406) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615939724) (lf 6420178592157042720796) (lf 1108019660161204266) (lf 8117414157133615939724)) (node (lf 4094124061) (lf 17248092168) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1098955284019249160) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 891806189405683732) (lf 3252619) (lf 3252619))) (node (node (lf 11879653541) (lf 8855220868584682405918) (lf 137454926381166) (lf 11879653541)) (node (lf 5704884229) (lf 108862456250388) (lf 5704884229) (lf 5704884229)) (node (lf 1777825) (lf 1098971776693911560) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 8781415873493153955862) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293082253) (lf 3309943) (lf 765703207124287526) (lf 95118293082253)) (node (lf 16174686377) (lf 8043708253324154880046) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 1071947981584711718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 108861046964236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782161559) (lf 9297942718657935556624) (lf 8781541983078813581350) (lf 118209782161559)) (node (lf 3825639449) (lf 9372081008709192351820) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 17248632906) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501134042) (lf 9076599803072016171022) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 105014032031887) (lf 7379472334386467536924) (lf 1098993769745367090) (lf 105014032031887)) (node (lf 16980091037) (lf 909815644810723340) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 693629111150739464) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 13288128532) (lf 3178765) (lf 3178765))) (node (node (lf 128654538801323) (lf 7600896314765679738910) (lf 128654538801323) (lf 128654538801323)) (node (lf 15503909063) (lf 801729254424723478) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1098989368880218120) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 9224263832052555104278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1216014783430656015) (lf 3441021) (lf 134151828439082) (lf 1216014783430656015)) (node (lf 1482805) (lf 9371864822732938641460) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 11409825834) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537923154006) (lf 9224443970540092112908) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7969822190145161576584) (lf 9150512881256066826256) (lf 9076870032243798425638) (lf 7969822190145161576584)) (node (lf 34638576115755) (lf 9371927891819419615318) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 15973228654) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 1099009160492466190) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 7822257242551085383708) (lf 9224281872839343685702) (lf 99517413531813)) (node (lf 12819292319) (lf 1157509776159227918) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 9224047651573859532808) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 135256305745940) (lf 3293463) (lf 3293463))) (node (node (lf 846773498580123788) (lf 9150512888952648220702) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 181425459019851) (lf 90170759266330) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250187) (lf 8781289767206029213708) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 9224480004834669281302) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ede5da8bb7075d4ade6398c71075d4ad66238c49075d4ace2ea85cca5631e4c957c8450f792eee5dc8bbb075d4ab62ed85cca55713ec2b484ae8a1705ec28580fea55305ec07f52a782ee0de40b147638ec621cc40052a5985e204a951c08125434a543fc529fa3aa200267ac4bb19ea0f3a94ec6030b994a6e2fe85cca53317f4945529781021e9c94ac85b0ec94a4e1029282a52317ec947c65525154a36301840ea517175c2e6473b879a1fdc39d880107f54a0e3009282a513135c24e52878bf61732942c5fb081d4a0e19481e2a503195493fc5f90b9949f62e7870d0d4d1c2e393870aa4f71cb431f9279871e214442987e88e87044c3c98743100a0ffa426c87d109949de409887590b621d293ac1f300cd49ce32a85cc903f222440f480b9112202a8f8c20d23e20742938c7a90efb21143be4af38e6a1cc43978af90c162bca937c20f042a2e22934c5232481482e2e083ad0756018c05b4c9f8ca6482a133c2670bf2327c32c92690b9949b692583cca4d720bc3fe52698b9e099a3a5c7ad091e1d2c40c5267841a0752932c00924c748e40009261a41a1e4292fc74b0f8149763df874780021d1c3a2525b87fe47ce8f981d4a4b347ec1e652558e961eb2922c7ad07a232be3a587fe993f099c2fc818b0e6a1ccc398872f0b6e16bc65786510bae1b7c370920b0c5e1a7434f850f05f6152c21584b1053a112464f826d245e1f3465f873b0fee0f4264fcc9f23da32523c7c145022602043c7922390e61d8a8edd223032d32be13385f90e6a1cbc9228caf04ce17e439a87310e5e476c37286df05f617243258631040a348490ec2a5243a1cfa929c7350e6617bc2f883e3034a0f340c9924b8ffa20bc3d551db885632bc13387350e66143c92585410892494c8ed8cf924aa1cec3fb83cd07c6495e2e785eea4ab1ccc3988811091a127c690864b0cd9476e2fc87350e661cc439782a524aa1cec3e6826d05f61b842e48631040a065c3d587470ffa476c1e652558e6a1ccc3d287f7032a0f340d283e30bed494e13385f90e6a1ccc66882a524a61cfc3e6873b0b9e17c43d29234a4a71cc439782fb0dc2192c665524b84ce17e42db85af2496152a928c3cd0fee1cec40083fe995f099c2fc8caf249f192c924524d99120f42925c6572493173c2e652478e6a1cbc922c5cf0c5d490625c91ed87a233d62478c898fee21cc4084c2f90b6200a133c7310e5e47b413392370dbd1cfe152826c84cf47b4133873f0b9a192c32c8cae900f19642e6473f900e172439f924119e91eee254866c8e7f47b4398872f0b921b8492383290a1e1ccc644866d240a127c61e8329185e0bec8e687bb0e7e204c2464c899a2a0bec2878c89239a1eec39f8813248a123a407c7f1101d491e1338caf100e1724920c7310e6619b4918c5bd0b6e12a23c6c12900120444065878d0eef21c43bb4267900e143c8f687310e5e48c42e486e105f649049218cf504ce0a942e88cf8a47304a408842678b921cc4399866f04fe098c13387cd0e761e943fb85d124712a4e307860b152548e60c583a707320b3491c52438b921ccc3989243091e123424f866d248b174469084b90ba6332a921c5c90e661cc440b87470fa609b413582a504fe19bc2e88d20a4831ccc3988cf11a2a19b4337849f04fe48fe135922d091948f64178816a477211440a52398e6a1ccc39785d3197e06540cb81a50bee0f8c1e6860d0c1e2aaa918d231246f192c6834aa78e6a1ccc3978aaf154e182454a5235834a0652919c20f03a148c68f685cca45f123c136922d902e20bc3e9522b842a065a914c8730f99489e68c843519a1482e399872f074e0e6434e869f09b60b2a403d1ed0e621cbc32b86e10a82201c194920b1949489609480090195482e8f686570a821cc4397920b0dc1488e3d2873b0f9a09b2910c7350e6617042de85d307e617da90fc5bd0b6e12ba905c8070a1e482a90ec19723aa1f3290dc2690f9a1cec3d28194a4330a8c5fc52158ba61152905ccdf05f648542088c3b2416485e20b8b6aa41716dc1d683a103e6482a90ac7330e620ff4401873f0f9e341c337827f04d51d7e438875ea42721143e8521187fa483e0008803241b216c39e4807900e340a905c13d00d948262e88d18900f173417d850f100d29e633e8a7895ef19ec57b5207886a480a902c7330e620a443374807900e3202901d1ef07fd201e66f91cd0f7e1d1c40383ff086a174c66151f38f7e47be4178806a3db1cc439785cb0bfe18048f786e319be143c2e585c70e6a1ccc60d8c811a06083c90183ff1002201c39d87470f4a1efc8f68307194a47cc13e5203887210d45ce801b1985480621a91ff87fe47f61e891fba3ce20023f8c8710fe147e6183826ca3eb1cd439991f4a3ef07940e851f5a3d2064a8f9c29d23d206428f7c60105f6171c399873523de322468a91e9041e47348f8c7b90e761e940c94a6f8e6a1cbc5378a730c120ffa8f7c5cb07420e6419787330e6219bc1488c3aa3db32048e68d02a3d7475c0ea51e9834a17c28f3c8730fed479642d87baa3c72bc43058aeaa3c31a7416184e0a3bf172c26cc4d9093947761e791db87c617ba8ecc20f239a065c8ebc7b923ab21cc3d251d3886a0f428e8cbef041e2f728e7c7350e5e089c31851cd841e07528e5c20f032d4726235824b0c7d) (ReplayFast.packedGroup 6 0x1dc2416c75510591f1e3ab879f02b11f16444879e8f871a143e687b790e621623d8c2a701551e766618cef0972343a3bac5cb0cd91db66528d0f074e0e6450b46f18176240a2cdc5a70d624b6c41a446b94f6183457c43499966486463443458e6a1ccc2fb42858e6a1ccc2e085bd07560e9c0e483f30baa17ba123c33303c5011e0238c3a82ab011c39783a10756080c519815111f21edc991899482a30eac2e083ad0176045e00780b680931d543ba4047809206143978049008e1ccc39a83ab073207cc54585f10b9e08d498e8a588093011c027872f0e662b743988adf0e6a2b6c392804915a613d42358117146605fc53f834505c21ac4432874d0fae0a140a889790bdd054639987310b7a16dc33786730c9a12a208bc247069207ac320804b909a1f12024c047009e1cbc3988adf0e6a2b6c0a88025009223e40ba824d08de02a43b6874d0f8a012c53f817f14660d240f5404b8e5e054402589350092045c47c4151808e013c399872f15ba1cc456f85bd075a0e9c0a888f902aa2654036855f069605fc53f82e10b3602f43d8459b82e21e720aac5c107560eb405c8071008e013c397873115be1cd456d87250b7a16dc1d383a100be28cc1238349162a2cfc0f587c30f8e1d5c3a8879f110204045e3813d0de224d407681030b362fb40aa815d13ed0546023809525ca1cbc2de83ad074e29fc3d881178e661cbc56e82e10e622b7c1a2873515b609340ba8095008e1c942db83ad074213e40a880bd132a04f403581f3143a1d343eb887b050a045c180c38f0fce1d3c43386b0822f098c397873115be1c9451589f7022a045c55a8ad9060215643764a2b8e5e0e9c1cc836f06d62964055819b26120b2a50ec7330e5e2b7417087250fcb219435841518e661cbc56e84f905c21cc456f83450e6a2b6c237824d02ea011c02787250b5e0eb41cc82890fae1d343b687830fca0294079838f00e203340a8816b13ed092e2fe91ce808f1cbc2db83ad0742011c51581411329011e39a87330e5e2b7450e82e50bee1cbc3988adf074216dc1d68141132a0d2c2af85bd074e011c47c824b004a00bc3d8c1011269092e39a872f15b6092c3988adf0e4a06bc3d8874d10f61bc2023c7350e5e2b6c125873315ba1c942e083ad075602ec0128047035e24d43da84f90ea221ac3584a2b8e5e28ac53f85c1075a0eac0bf81c5146602ec3db88f895171cd439985d5036a17c2515c7330e621cd41d3839904fe341c902866f194a172432485f11a1e06d450bc92918b925e613183a7073217542e88c651a4224a616688e7854a02aa428c79b10fa1e0a3fac75110a11ede09381e500a201bc5b5463d8eaa1eda055c0ab243e18f2055c72f0e6a2aac3998aaf01562a2c27a846b0e4a16f41d683a70fea28ac1238641109e1d3c43386b105ce4c9449447f58e661cc439a80ab0bde172433785d50bee1cbc1d583a707424c140bf802504061fd499389288feb013c397873515561ccc55780ab151613d4235872505ce1ac4433874f0fea05cc3b7897900be239c12680a88feb1cbc3998aaf01562a2c27a873115621c94996463d8156341c39a87330e6219b42e485ee87df05fc14d40ab815600942de85c107e61cbc05580250b5e0eb41d583a707420e6400d801f07ae05ac3ec8bed15462764068892881571cbc3998aaf167e2a341f7873515564cc4055884f0e9e1ecc31e84f91252012c0d78a168fe31fc43fa4a8d85ca0b9c50b804b125118f659f83ef0e5e1cd455593310156213c3a788670e662abc234c7250d6102ae397873515561c942e085b70b5e190431e846908ca11bc3038a8d1532239c21480ab08b94cc6125824d142e0124473532f8a4a3362996c34b0abe1ac43788865265721f443d478b8eaa1e2a994c24b0c8118de0bf85f08c6b18dc2e38634a64f16f41d683a7264b03f40088100a64716dc1d683a102814c861d0839904ce0cca987c657261d4c7e32c832b04f94c766408d03041e317298dccd5086a346a902c64f24094c662479317800220544228740a62b175c317531386560472988c0ed10e3000401e87370eb321c43ac530f8e621cbc36f854504cd32be3d68caf079d4c361d583990042006c119530b8546476a984c3ab0732007400b8232a60f147c246530584ae05fc0e4530388f20fca971c5af0e5e4b8a980c3990b5e05a297fc65505954bf60bc813ca5f7195413e52dd8b4e4b7441a52f98b4e1c1c4438830a5ef219c35752f58b9e17f493952f38c961732978c24f03fd4bbe3fb83cea5db0a9c1548e3ea5d7194416752e98fca0e3a3e0c7c1195e0f32973c4970932195c2a749ef93de01dc03a89b693df27bc0398a54a5ab4b541c752e582fe01aa971c45708ba17ec31846a18d42172435252e18ca21a7296fc30904d948a63aa883c8ef748a43bd52dd8d5e4b6e3a78866a5b321f43e2483982f215c4032813e903721f440d47538ea620e42d347438a4a1d0a96bc3d500454b563f188879112221a969c8730ef54b46859852121514b3e43e87d6a59b0a241c787d710fa1f92965c48d02264b26409879190b61e42963c30d12294b1618f82b90cb209f23ecc17b255216f41d7479d82720a243ce88690fb14b0e32885cca583192c95fc6010b994af62f085cca5770d5412b83ae81f305ec07c416382ee058a95cc4370799)) (q (ReplayFast.packedGroup 6 0x29dc27084e70482194c33a812304e6098c1a287d912720b9c2e886af0d3e2194137874d15021f5c05e8286868b04e406681710e5e1ccc39a8b0b0e4a16f41d683a7004a029c07e876f12721d3c17392f684e71cd4397809f0aea2c0c09c80cd0b7a16bc2bb8af507320eb42bd8a0f02d6112c27084850e622c342af869302060fd42cf80710112240c0488a77048209cc3ab88270a561b04287812702460e8453f427382720334398872f0e6a2c341a5855f02e20eac1d383a107321dac3cc80a7026a009407687d91271027e2878693024e048c2878693020604e40668127008a1cd439785bd0b5e0eb41d383990de22ac408f816b01fa027c49c80bd150209bc13980ab01a62c0c1a287330e5e17042de85b70b5e171c34f84e708962ad6214840895630e841cc8a7f8662180c1a2c3450819027e09c80cd008a1cd439785bd075a0e9c07e8b4f013e24e23c1c3a707320b2c2ef82ce8de3143c3498139019a1cc439787350b7a16bc1d683a707320cac2ff86df0ca2195c16784e301562c0c0698ad88d2704e406680450e6a1cc439785af075a0e9c1cc8167141e1a4c58381070af62d544fb8939019e02ac04f80bd15021bc461485ff0dca1b7c13792ea8de31cc43978735161a0e841cc86c10d8e2b441378332813f1cbc399873516160b9c27c8731161a0d2c2af8171008a1c942e083ad075604d43cd874d0f0620cc07b85a7004a027c37846938272033439787350b7a0eb41d38ad914fe1cbc39a83990b5e04e406683ad02ce283c39885bd0b6e03440678b0301562ac456e8afb0922153427185ff0d261b82558c72f0e6a29fc55a8ab115f62b7605f8bb094ff1cbc39a83990b5e04e406683ad02ce283c0828ad1156a29fa4fbc139019a27da56dcab115b303f449c4ab18e5e1cd41cc85af027203341d68167141e16f406880cf160602ac2488ab109c52b5624884a8956b0e841cc86030bfe0cd253fc72f0e6a0e642d78139019a0eb40b38a0f027205140228a7f169604a45bc4a7f819a1cd439783ab074e0e841cc800f003600643ec893901a2033c53f8b0301562ac62e886930b9928e60469300827304e41a2c0450b8216dc21441398272011439a872f07560e8402382031472015c5b54139808a17042db8429068a04e40238ab1027201140088b5095631cd439780530082240a1a2c139038a0d1209ccab10e9a1e6c09c8ab50e5e1cd41d683a70b7a040449c80bd150217041d580450176240c56a834515b605fc0288a3882731cbc39a85c107560eb402280bb12061cc4586855f02e216dc09c4ad38e5e1cd42e083ab075a011405d89030f361cc4586855f02e216dc56c813995a604e256cc7350e5e16f41d683a7017e2b6256dc72f0e6a17041d583ad008a02ec48185bd074e2c740188ad9820224e255ac72f0e6a17041d583ad008a02ec48185bd0b6e0fcc55a8ad380a610a40aa4ab5803e2d42558c72f0e6a1ccc585872510ca4c9c49c84f905ce1ac2511c7330e5e177c16087e58caa1a7a3dac8530f691e7e1d383a115160a5a3c2c8690f0902863f3838e81071d343f240458e5e1cd4022803f0036005c00c8085010e29dc57a863501062f945ec8bef23a210d45f3860303be018c20540838e5e1cd40229327127200fc0418a0f010e2bd42c1808514ee0dbc00d8019002e01c43998b0b05ce13e40b9804f0e622c3439285b7075a0e9c1d0839914fe033c33a80ab0d5e0b2c43188650eae1d343cf879b02b2040c09e89a50abe041409c8ad1017a09bc540403f8e661cd42e083ad075602e4020803f0bed011639787350e660eac1cc89030142288c012800f00220054009804515aa11b45588a7724ae08ea558c72f0e6a16bc1cc83ad02d6283c3998b0b264e24e417384f902e6013c392824100e602a45bd876f14fe1d3c33a92f695571cd439785c125c618d2511c72f0e6a240c993893914462aac56a803115622ad439a873324ad2ad65908b370e6a1cbc2e085af08ba2d0c21d8af495631cd4399801700322ca453f85d10bdd2aae3978735264e24e44818a2314b316f42e083f294571cd439783ab0732066c119823b0bfa18ba511c7350e5e1ccc2d783ad0732007c00d816b141e174c52c85ef16060f540688af500ea2dea050c72f0e6a240c993893902e6013c511802f04922aac1a28ab10e9e1dbc05480a108ce01c457a83d514552ac6124802f0e5e1ccc39a8b0b05ce13e40b987250f0a1ecc43380f5019a2ac40d686af031619d453f4ab18e6a1cbc2d783ad07320f5400d8af5164205ac03a8a0e95571cbc39a8903144609249938939005e1ccc58582e709f205cc0278725001e004400a8013156202a43b7874f0f0a219c55580f495631cbc39a87330b8216bc2338af508ba2abe2e785f0955729fc33a86ae953305cc07b80a9151b1e14434876e94ff1cd439785bd0b5e0e9c1cc84e705a62c0c06980aa94b31cd439785c1075a0eac1ed801507ae2bd405c8ad5120600c403a8b2094670f5c2f74a2b8e5e1cd42e083ab075a02e448185bd08da0fcc56a4a1d8eaa1f7250bc21118c11f6e44487da93ef0eb41d385bd01f92656436897990761e2249acc5118ee083c66348f98abe169a09cc34b0271216642c85ee90f731945fa83a707320b4c69082a90155216602285f0909b1f1441847718f0a21a441a47518ea2) (q (ReplayFast.packedGroup 6 0x83c6344add8e661cbc2e085af1a3631bc694820f0ba6115466a931b14c2299433c867715b749140cb4a0f87560e645d58a6917422e9c11c86ff141e28463978a1114c92b662e485bd0b5e1274092815d09cd2b5e57e86c515fd2b4e2e483a707322b4613e801705a52b3e25883d0957b317468782a519492a2639880ab150e1b0c5444a798d921b1c0994a778b6e16bc1d583a107320cd42a78a7714fe324463c8c070a4a173c6428abd0bc2177411a8a7919192af66428c790e621cbc2e085af18ee115421a8ab194f62bc43628aee94ff16dc2d7854f07420e6419a85cf14fe33b467083ab073217542e8823514f2339a53fc5d31a26173c2db85af0a9e0e841cc83350e5e17041d5845514fe29ec2ea85d1046a489c5258a530dfe28e2540cd03086a330a53fc3a107320cd41d58a25061a17542e88235184a29e637f8a7294ef16dc2d7854f07420e6419a8a77192231e460385250b9e32145218a7f14f22ae253fc5c10b5e485253cca430e5e2bcc3628af094ef173c2db85af0a9e0e841cc83350b8229dc53c8d031486485453dc7310e5e2ae455f86c3157929e6512830d041e17546014a778b9e346c10785d518dd29ce397813314e61b1c52948db8c12236c03a89be94d317042d7898b08b528de51686c5146d290e307860d008928e660f85251a35289660f830d1a35284621a85d31721283e93785d51709283646a88f500f222e246cc9fd117e01e446c49fd80ea01dc4de49f78e6a1cbc50089fd0c1626e24f6cc0718f21cbc2db85af1922153c4d3c5250dfe2bc24c5c5c70b8216bc4c585d908ad26964f788ee934705144cac081000248343b2498b8e6a1cbc1d583990c6a18bc2ed823292b30eb451c493b82e202fc17180f68cc319842e649398e5a4ca205bc259016d24162c587229207290c53c8a6891f3475c0e7487f8906098405c435f86be1be2428c4790ac61712427c72d0c7d1bde335856b0ded213639882f50cce1afa0a0c179028120b632a849c904f0d2c37747d989fa163c23985c48faf17842ec823a8f4705bc23080790f37169c426815a8f33055c293882d0f451e260b8872911f11dce000926102191dc617384f90b4e1dc4079476b995e06523abc5d1193d1d5611281e28de3194c378474f85ca06ba3a6c54309bd11ae41d877282671cc43978733161e01143929327127605cc17384f90d62219c434876f109e04cc027846b007e2414126846f0c7e02a43038031005e2b5c51285e50e9a2be4515874e8e9b17042d783d508b911ae099804f0e621cbc3998b0f264e24ec173872509f21ac44338869109e1dbc0b9804500e2054c4828085010e29ec57c824308ca183431f4153849a11bc05241338e621cbc3998b0f264e24ec173872509f21ac443388690ede05cc02283ad0b7a16dc1d08141134e0544482824d08de1d34099807100360294053805300622b7c9818ad682670114397873102a2241412687250e662c3c993893b05ce13e4358886710d2213c237863f0c0e17042d783ab073204cc0a9801f003a117411d846a8e9f183453d415382a6025c5bc80ed16f5054e5a780ed16a104ce397873102a224143a6804508de0e842db83ad0282269c3998b0f264e24ec173872509f21ac4436883b0f12219c434883502e616bc1cc8b21163a2c9407a8133019a169c0b5815314211d36022824d0e4a1cc43978733161e4c9c49d82e709f21ac44338869109e11bc31f86070ede05cc1d685c10b5e0eac1cc8025002a004c008800f014e05ac22e823b14222be403c8a7a8de31ccc39785d10d391bb60e485f08d27180c295c64909e317442e644698e6a1ccc2e085af08b6115c2e7834587aa17ba143c17305ce13e407989950d6109ce659922f19f1055632485cc813f027c4d1898b0216256204fc09f13da041c56741398ba6173209bc5e10475045e08b813706160c34639413799220c1c65b41358eaa1e8a08bcc0718520c2460540bd85ca49e4320409f821204145064089861a074a041c5d90c5d011639a872f0b6e0eb41d08045010605044d24083808a1cbc39a85c1075a0eac1d383a1073204e4066808301761f64481893902aa011c0298b1d01da2d3a041c083008a17042db813502e21cc43978735161a157c1a5802501122bec04f80bd026e01142e083ad0756014c08b890282ab16dc04180450b82109a09ac42702a902f63cd874d10ca1cbc39a89f712721ccc58584f905ce11a204fc0830272033439a872f0b7a16dc2d783ad074e0e640818167141e04140838ad1160e153c36e8ada8113020c09c80cd0e621cbc39a8b0d0696157c3998b0b0e4a16f42db85af075a0e9c1cc84f10112040c0b38a0f020e2c1c2a7854b0d821214376887f0e9e207425180bf15b1022639787330e6a2c2c3988b0d027203341a5855f0b7a0eb41d3809e810704e406687310e5e1cd4586834b0abe1ccc58585bd075a0e9c3498103010600940448afb013f2b64278817105ce02fc07b88510269020e39a872f0106022457d40838e5e1ccc39a8b0b07560e641d083a7027203343ec893905ce13e4392808315a5022639787350d2602245838543246102263498139019a1cc43978735161a0d2c093873316161c942de85af075a0eac1d383a10732143c04f859d0b3e15dc2bd857515ea283c581816b00e20224048844b1206) (ReplayFast.packedGroup 6 0x8141cc83a7059a2bec5a88b4f0b921ccc39880ab0dfe31bc65b81970f4a21cc3e6826904fe19bc6924b5194ee2d3e00b834896970e641d382cd198e33546688c5111ce32525a1c7f9162b1bfc585c85b10821852580c19715fb1d1c3d54a779a5231a46598a7718492bee68d8c611a32329c60f8a9f854a29de18591da93170e641d382cd0b92171c2e085bd0b5e0eac1d081df03c60ccc00b84e706921c0424e8455023604640498151001e07cc0e480bd13162854663498b8b8216bc22a80ab0e6a2a9c54986771315285668c84c117dd02f605587350e661cc43928aa1151e290454f8a9d139e25d450a846506e2090c0b7834b017928464948a1119a124a64948a768f0717443c14aef8e6a2bba507c7350e5e283c52e4aefa3b62a4c05547839756173c58e460d840a476a105c20b0c1a2e242ea85d30e5e17242e387310dbe0eac1cc83a707424ad4133854718f21b8419585c10b5e31dc57785d7046a321422a8435002e1e0a577c72f0b92171c39883ab07320e9c1d092b504ce1b7c2a385cf15f918362e885d50c192b965478adf8cf22b92534c7350e662c0433c8a9c942332fc25e8be4925312e42608be8902b00040ea91e50e791ef625d8b248c1b082c30685d30b8e1cbc2e487310dc21b7c28785cf12520bec508832b04ce31a46288a6918aa150462c84b9091e205442287bd03aa290c9204a69886a4c7492d4a1187560e6411a87350b8216bc1d383a1059a0cbc2a38455002e0d240558a9315f6262e51f922719cd24a617d8c611a32099c987832b19e2329c152922f0972006c66347c78856081431a434996162f641a482a71899183639785c90b8e1cc410586df0a1e1b8417d83ab074e0e641198b85174e099c987854706562e645ca8a6913160b345c68ba1054a48bc1078a110cee2a9a105c7c70b9e082c5c4801b0ba217546428c91191a1bfc63b872f07560e9c1d08399046a4ad44948ad915be0a745778c7d09721832577c3a107321c0458a4adf81560aa400b8bdc95b316f42d78ad8841717541054a7799f212ec5fc460d808a29b4342860d10be29ae93583d08e9b1b4493b848e8417174c2e883ab0732173c11a8adf0f8e0e9c10582d3002e171c39785c10b7a16bc5d58ba1170a2e9c22e8b91041e1bfc20785431732137c25c8a6c84170eac1cc85cf046a2b7c53b87c70b921cd4398872f0b7a16bc13e8aef0e9a005c273820b263a240c6688bf90e0233e425d8a6d14ce29ac30486c323d91c062e485430939082e2d785bd09ce040c39a87310e4a2c5c6638c611a322fbc48184c10552082c0558a9d15421c043618a9b0a86046c67889cf091e056440887a110e620ec3fb87a510aa0f3c8e481948e9b171c2e085bd0b5e2e845c28ba708ba083c481874d081d2bbe2de85af17562bbc694890315b3005c2734a7795be173c3e383ab074e0e6453b85e10bba08d41668ad900362c761cc83a7059a2e845c28ba7171a239e37f88e695b317742f085c70b7a16bc5d58aef1a52112c481840f002e150c2714a778baa17443e385cf15be0e841cc8331075608d456c8a77074e0b345a18b4b19660c2458e4b4b8b7a16bc37f89030e9a29ca5a1c5cf26392c3e0ae812495b32eac57785d10b7a16bc1d38399059a34a448184df0a862b6253bcba11a3617441d38399059a005c68c85bd0b5e139c53b4abf89822c9255dca430e6a1cbc55d860b157d2b7e2ea85d107322c3c1d0833515a62b7a59fc8730f4a2cde0cb8b29853a09f258ac3350b920e9c5684b078b9209f256fc3ab0732173c11a8b0f07420cd41d382cd022e2c1c58e8adf162a318462686ff01560a9c00b8bd8964b0f44590c0010fee21cc39c4b1d87320e9c1668abd14792c561078d02960f31bc5778b06961f0e841cc83350b9e1cbc1d58bab174208e45bf85d50ba20c345c28ba724de1bfc5294b0d90e64bba585c349054a0aa45f04b079a52487465b47c78f8e2e242e785d50ba22c1a3c1cbdd0e6a0eac1d383a107324adc3c182a301562a4c51f4b078ba62bf2494cc8d07560e641d383a1256a24a495b4afd991a0eac1cc83a707424ad46428c790b8216f42d78c7708aa10d400b8bdd09ce0b4c15484c1151d1f1e3e38b950baa2bf2581cce719761cbc2de85af002e2f9c27384c114d92bf62e885cf19c2315410783ab073208d467385d315f716f42d783a70732005c27382d312051f1e2e887c695f31cc43978a6514c62bd636286c324b52bbe68d820f18dd1f1e2ea87c695c71bfc30a4adda63632dc542ccd50b7a16bc2738bfd09820a9c54749038e661cbc4814a77998e2fbc65384c106120a9c54247b18dfe1ec2507cae90c162b8a3e3ca770b9e283c399872f0b8216f42d783ab074e0e6411a8add0ba6115400b84e705a61f1c577890392062bd433c867714812bd63978733120602ac33d8a6c95df0e9c1cc801705a616bc2de84e70e621cbc9138bf9147e29945318a5d06921b0c06a8ad314be046c4dc47c7874e0e6400b82d30b5e16f4273872f15be24d45778ad30f8e083c52186ff17b2130457447c782061cd43988725162e31845f7820704160aa426080ab153a2a8454787010d8610b454d863f0236212c3e389ce95df1cbc1d0839906622bbc1078a430dfe31341848abe95df31846538bef054a0c242608a84907f21cc41f4adf9a32)))) (q (q (ReplayFast.packedGroup 6 0x2bae2a3826695cb21e43684a218a46281216dc5d505b527e64708075138922f64fc807311f5222e5728ae890cf288468c479d80ee01e445e46af8b5e16dc2a685bd09be1cd4399872f040a1224552880315da2bac57886770c163462244ca0f0f3a346a16dc5d1091202f403887330e5e1c942e085bd0b5e0eac1d3839909be0b342e7845d04762c2450b890319a231a46598cf91a3210ec52e8a3f14ca298425984b7053e0a8416d86af0d82219c383886911152c2605e807107320eac2e7823b0b5e170422e8489074e0b342de84df0b8e1cc439781e305f62c245a58b4315f62c74552843b042a240c5328a6319662de467c4b098b8e02f403883990756173c11d81e309120cb4584932116092d0e0388399075608ec2d785c108ba16f426f8b4b15f610ec5074aa599aa2a946944b1d968631a2584c4890b92171c398872f0dbe0cb4287932118a22c7463444898ba21222582cc5108763182536c5af0b8202f4038845d0b8e1cc4397840f143e29945318a5f0d863492533c3a10732099c19a4a1f960a287c6634489817a01c42e485c70e621cbc2e085bd0b5e0eac1cc84df091233446348cf914ce08cc2e7845d1a3210ec50784b305b61b84195826685b71cc405e8c8d041a298c3998a610e5e299439283a1073234a436286c3148e499c52f833502321ee44b388730f4a48ac16d932c94cf122466880bd00e2171c2e085b70b5e0eac1cc8ae11a52173c22e823b03c60c9c2a6928d15511e76398872f0b6e16bc5748ae713161b142a68327156d12262de85af09be02f403883ab07322c2411985cf142e1e74481829d0b5e170405e807108ba17242e387350e661cc43978a5d14ce29b43048c61198e33c40cb84370f563384417840f102e143c244849f16a319b468a4a17942e083410a8c84942f285c6244b4398a212e462c4b1da4823162585c3d123ce1ee2584c5bd0b5e137c05e80710b8e17042db83ab07322b842e7845d0476078c193854d251a28d4582879d141d2c1621c843b19752b862e485c70e621cbc56ec3290dc12b661548be924d22f52569cc5105522f92563c8e300e6273a562c5cf04752a9625c8cfa953731bc1548bfc951300440e44a358b5e1704038845d1a36331c6708a21086e262a510ccc7097233c250fc43719c102f62ea85d30179200e401932f182d200e291851f182503fe6788d1918c216f42d783a707320b4c27180ff17dd1e0e58e8baa84172a2453c873101562a243628aa4808b1cd43988045160a1b1456440bd841617242e387310e5e02f4370832d04ce2e142e8872f0b92171c39886e106520cb41338c4d18a21b7c28782fb18d2173c3c1854118b212e45a7922e8f0731846268c5118aa10d41ff880310b61f3c5a7826c817b082c3c18b9d0ba202f2415c82b1076223a4cbc60b0c122b6a4c5c7310e5e2b9c57486c315c125669368196926f1cc4397898b14f22b1c3618ac492532d0c1e8484196161fe233dc85b108104fe2908ae081ff0aa425e8a9a817b02f41938ad2817b02f411685bd0b5e2b6426f872f0b6e153407f8cc719aa334465f8c0f0dfe148c57f84bd002e2f9207fc5af0b6e2b642a680bd01fe023c94640ff95b202f41168b510b5e16dc2a685bd09be0eb42e083a108aa03fc56981d7008e021409e8066808f1cbc1d685c10b6e0e8409f84271a06337c37f8435146a265c5b58057008d03fe68c8ce719f210d428f8ae1002e24a205ec5bd0b5e2b6426f85c90b8e1ccc398872f0b6e078c193854d0b9e02f46638cd519a232fc60786ff0a462bfc584867b015609bc3378cca817b2b642e381e3064e173c2d785b70a9a077c2de84df16a202f4946842b01fe24dc0a886ff0b921cbc1d38399002e003c169892904f2240c0559305031a288249bc72f15ba31820a8ccf124d2307a07fd28d075a16f41d38399184a33e42918017001e2564169892917f203fc5028a9b019e24da05ec5bd0b5e137c2e483ad0b820e9c1cc84551552005c00782d302ce24a413c890301264c140a8805f017a287c6308a43141d287e0c682a9143e290c5f74aa98e6a1cbc68c8ce719f210d428f8aa896a316bc2db854d0b921ccc3988d2919f612e45e3928d08560f443fb88731022122c24f8b50978f2f1c98d8cec97eb147c5f3d20f07fd2f8662c926918052f1e6948cfb185233b4290924095b317242db85af15b2126424e8bc715a60c9c2a785c70e6a1ccc2de85b707560e9c007808f08164c0c2fb81c9240a12ba5e3c5c90b8e077c1d38399002e003c1698279260a48825d8c6ff0da12d463368d2495af14941ff4aa9a3c6297a4c5c7310e5e2b5c56147838ba21e0c10587350e6216f42d783a707320b342e78b4b1316137c57d8017069224a40558aa1153a2aa437f86090c162b6c6374aa987320e9c16680ab169616f42d784df15f634a46348cb319f22d4405585c70e6a1cc4102860b03c62aa417d8b798d86490a57dc399074e0b343988d1b18c234646538cf1054a12e40558aa10d8a1b0c9174add98b2300c37f84b90a462bfa4c5cb4b07320e9c16685c10b7a16bc4c5820515f6005c27383490e0202ac22a8aef16aa1bfc56e8cec96ab0e641d382cd069202ac3988d1b18c2329c50a8aa116a31b148ed4aef87320e9c166834901561cc46948d1918d232cc673843515de1b1454b4afb9316) (ReplayFast.packedGroup 6 0x11743988399075608ec531872f14ca0e841048335148e1b14689420985b617242e387310e5e1b8436f930f15e2275206fc5cf0b5e170405e807108ba0e641d5823b0b8e0eb41d081df03c60c9c980820901be287c205920b1072084c2e88be908763342109c733017a01c41cc83ab0476084c17285c70b5e170422e8a1f081e0b6c2e487350e621cbc2f282e100ea238446d867716a2235a170c73304261cd4398872f0e4a22bc4e289bf138626dc49f846f049a160446d84f50f1218fc3fa88368427270403a88dc81bf082405e80710b9e0e641d5823b0b5e170422e82e5034a037c2e885e518d229540c987ab105e1d141dd800081bf082457080bd00e2173c1cc83ab0476037a104c3ad017a01c42e385cf07320eac11d81e3064e4c040ef85af0b82117439a87330e621cbc1d088bd143e2c1403b80791486102c1098209162e331c9058839085e231444e88c1118e230c1a58be90cf222cc137927b05c222c245ec0bd0b9e22f42e889ed98d2085468c48bd875a02f403885c70b9e0e641d5823b03c60c9c98081df15c216bc2e0845d0e661cbc2db83a70cea27b42a7840b241627dc16988ff120219dc07388bc92032804039890091ff27fc03988fe93ef02f403885cf07320eac11d85c703be16bc2e0845d15c216dc0f183270cea27b42a7840b24160eb498082e50b9216f41d38279260a27dc00884e693ef2394399872f158e2b7c57449ed8b9e171c05e807107320eac11d81e305b6172439987310b7a16dc2d7849d0936139c4f6826f147127b605e80710b8e173c1cc83ab0476077c17285c9074e09e4008930491cb1ccc39788e515ee02aa472c6770cfa2a52172c5d505ca239449085d3022d248616d85c90b8e1cc439783a107321b8436f8545065d045e05e85cf142e16bc2e0807108ba0eac1cc823305b6171c398872f074e0e84198811716d6287c5328a63148e1b142e88d29059a2af208bc3a107320cc405e85cf142e16bc2e0807108ba0eac11987350e661cbc08b8a47149a293c5298a130c1219e45f448e58ba60b9416d80bd00e217242e387310e5e17042d785cf08ba23945b582870a8a1b7a143c5af0b8202f4038845d07560e641198a17143e174406f8ce71a522be464640df8b5e170405e807108ba1ccc53082db0b921cc439283a7073219d455e89f715da0b4c4f68a5d019a09bc06f866f14da28ec4908491050e030452d48e5817a0b942e78a170b5e1704038845d07560e6411985c90e621cbc1d088e515e20cd42e8827d053a284c5328a63148e27b43628d28942702f450b8b05032e1e9443987b91426335421d8d1a942729fc1d08399066a284c512830d0876303a53fcc7708763212509ca1707560e6403882330e6a1cbc5268a530c12075464249ed8e621cbc5328a63148e2bb43628c6f15b63352472c0bd05ca173c50b82db0b92171c398872f143e239437086df261e275617d850f1892496c62a48e5817a173c50f82e5142e16bc2e0807108ba29fc2e88c8513da3232172c5d505c91cf639e800085cb02f403883ab07322b1417247dd96f22b6a380c9d500ea2392355c80d10a6208a172c5d30e02301c5fe87010b8e078c16d80bd00e21cd439987310e5e17042d7930f05ca4c842e7845d16d6287c5328a630ba217dc6688d2919ce0f8c361925085cb171c05e8bfd0e02078c03887350e661cbc39283ad0b8216bc13183272602173c22e85d10bee2fa46688c2507c610ec5328a61142626e44ac836d05ca051415587dd0fde21bc3554bfd8e022ff4603c5d118d12ff638080bd042a2fa62e792088e03174c3804a398cde12ba380c7010cea02f4038872f0b8216bc1d383991472173c22e8c61160a299455e86ff059a2b846374a398e0219d42e381e305b602f403885c10b5e0e9c1cc8a39059a4c842e7845d157a287c5b5c543081d28e616d85c7261e02f438081df03c601c42e487350e661cc42e085b70b5e0c9c2e785f708ba0f8c51c829d04de065c33787ab14da20bc2a787fd08162fa42588b6b079e30ca5f4c2db0b9216f42db84af093128e62d785c1017a01c422e82db0b8e17243998731120628e455e8a1f0876103c248866d19952af64fb8a3e9473240c25885af0b8202f4038845d05b6171c98785c90e661cc451c8cc693ef1ccc3978a650cf22982380c6750b8e078c05e87350e660e9c1cc85cf0ba617dc1f189f7059a1c046288c61160a0f343fb887310022f541968c6f0dfe2af40554bd58b92171c398872f07420e6419986df15e2143c1ff8c548e0319d41cc83a7059a1ccc39a85f707c6174c2e782fb05b602f42e3930f042a4c845a58ca7054a1c0425883cf151f1fdc43987cd0e7d1c0605582db0b5e170405e807108ba1ccc3808a1f151e2de633b8a9493ef174c2d785c1017a01c42e7845d0b8e078c39783ad07562b84193930116f231845828c6f180627dc37f8073028a24045ec801101712de605e80710b8e078c19382db15c21ccc39a85f707c6174c2d785c10b9e11740ef85c90e6208546638b79096228e61e787f710e6200451c840f16a312445a84a39943e338451c83fe96f302f403882db15c216bc2e0845d0b92171c2db849d0a9e102c61e8b6b8b8216dc584c1f308512bc616d85c90b8e1cc439785410dbd2176422885c85b7174c16d4aed8e661cbc532867714c1)) (q (ReplayFast.packedGroup 6 0x283a244c20904e616dc2d785490b7a137c46388fe87df054454585af0b82082408b845d075a16dc1d583a107320fbc205840f0a9a0c9c0f0820300ca047400e816a87df16bc2e0820908ba16f426f83ad0b6e0e642a4827311b62704694813f11160c9c15f816b024909ce2db85af0a9216f426f8d19146a2e820a8c5af0412045c2de84df02a22bec3c18b4308762c7410a876482a3045c1048399075608ec2d785c108ba16dc0a8840f118a078a0a8c11704120e641d5823b0b5e170422e85bd09be054468d8aa51382283a0a8c5b70b5e152408b820907320eac11d85c108ba16f426f88bd155228d407f4117803216f42d784df04121cd41d38399022e2bec166815118de32dc6948aa5054a02ac4cb8a9c82a3045c10485bd0b5e137c57d801707320e9c16685bd0b5e137c3988349142202ac55086ff0d8a1b0c1394117891216bc05e87350e6616dc1d383a10732045c207854d064e005c0f082d30be2173413b864f07dd045e2de85af09be02f439a8733085605444ff887b154a19e46378d290e6a0e9c1cc82d315361e9408b49ff864e262e04781e290f7054405e87350e6621ec33cc6790bdd239e00883f290f702f42e6864f10f61bfc6904151841202f46308d1b1a32054419381e3040a494a244c0190b6e16bc2a485c1041211542de84df074e0e64244881795f60b3440b87dd98de32dc69482a50fb9205e1cc83a7059a237440b843519ce239c64b48178b7a16bc26f898b002e2842244c5b70b5e15242e0820908aa01c42de84df01fe22f45528ced027e4c6c1938817091122f62db85af0a92170410484550b7a137c46e8803118210d445e83270d5d230667384b919b11abe2e082090b5e115405e86af24a503fe2db85af0a92082468d8cf119c2147c46080fe850f02f4399872f0b7a16bc14349f78c02270a09fc5c10b5e1154676931b0b5e16dc2a585bd09be33b467d8aa5027e30a24eac5c1041216bc22a80bd0b7a0e9c1cc8c6118d2315463784350c02084c166888b09be270e32b85cc91172394399872f1115179605e85e49383287c21a8b94937f1cc43978ae7156e1b1457449b789261732490c5bd0b5e137c10485c105f6006422e840f0a1e248437f8cf9174e24de21d91ec92431cbc574843b0e9a2e6247fc5c1041216bc22a898b143e290c21a8b9519ce089437f8b0291bb16dc2d786c10a9216f426f8b1d18aa10d44c547418e82000246dc5bd0b5e137c10485c108aa200c463c01d1421200e2db85af0d821524397898b126e10d41938ce710061bfc57f48c5864e15323eec0ab1a361cd439985c10b5e11546768a9326361f72461c267178d23061048017174122f653d8a790e621cbc55848b3994e0a9468c48b18b6e099c2d7854f0b8211546128ba719ce287c10a852514bd20e61d38399064e09f409280e105a5205e04581248f4b02ac3058a9c8497025c03f4209817a092c1048c5c8f130eac1d38a88841317f439780bd0e6a18bc2158631040a08243b2852b19951a968f387cc841702f4399872f0b7a16bc1d38399059613843524209817a092c62e82090b821cbc05e87350bfa18bc2d78631045a115c102842b04960e9c1cc8789059a1eb43b28cd119aa325415281970f561e944178873102e1f3441c854304160bec8ed4839854a02ac3998731197e1cfc53c86c5091e19dc55647ad8e621cbc1968aeb0dc91e2605e872f0e6a17f4318862f040a10ac2e692530c9e332a104c72f017a1cd42fe862f0c620814215824b041214ac6328ccb0ecb02f49294209817a1cbc39a85fd0c6208b431782050856092c3998209170a314460185ef07c60f343fc885b0eca02040a28bd90cf3004452c4209841202f439787350bfa18c4102862f0856494c13386788ed3148c2464767853a12c456d4745817a173233cccd119aa325454f8c0e841302f42fe82090bcb196c2e644f58fc21da2217c82f0ecd0b9626083d0841302f4399872f0b7a16bc10482878caa478434f42098b821cbc05e87350bfa18bc318822d04260eb498082050856092c39985bd050e0824170c01105b70fcc2f742098b7a16bc26f85b70a9a28441048cf91a522fe4612814514410a1e5c88b7f17322eac9348ba684271cc4397865915b9082650883a707320b4c2de85af09c2082408b8be118dd08266078be515a605144e7411795b62b6454d40df8a46123a05ec5d30baa037c05e8921022d02f606f82db017a01c42e385c10b5e0eac1cc85cf08ba08ec0f18209143e2c145b593208413171c05e807107320eac2e7823b03c616bc2e0845d01be0b6c2e483ad0ba208245b5832d16960a1c109816b0236038c24e42878ba202f40388399075608ec17281a50e621cbc4f68c6919ce34a45328a6303261b0c3d683ff0fc22022109c39901be0e9c2e882cd11ca0f443fe882f0f560e6406f83a70ba20b3405e8071075608ec55e82e5034a1cd4399872f0426240447f8679152606546304213817a01c401f42098732037c1d385d1059a171c05e80710756173c11d81e30b5e170422e932118a231a45ea88e523f9037e2ea85d30b9e0b6c05e80710b8e17042d7845d01be082450f8b0515e22dac5338b07053a284a104c0bd0b9e037c2d785c100e2117416d85c704122dac14385c90b8e1cc4397832b0dc1082605e85cf01be285c2d785c100e2) (q (ReplayFast.packedGroup 6 0x1ab2054c175015102960ba80a48c831cb432040f782e603da079c17301e503c60b980f081eb05cc07a46ef8e521bba3d0c7ef0f951e5e41d87a08e371f8438d47958fc21f523c9c7e10f2d1e063f087808f1320bc3ca477f905e1dfa3aec82f0eb91e0e429880c8ef321a4410476190d220723adc87d10511d2642287928e8b21143bc473990b61d8239bc8730eb5169e41e85a68e4b20dc2d34723906a169a390c8330b4d1c7e41885a6871f1fac1c7471d8fd20e3a000c73700011c6e3a480008e071ce4000415782de055a0acc16f02b1029e0ba80a682b705bc0ad46fb8e5e241237bc7310ded0d7e398835e816f05f405b415382ea054a37cc0bd15551bd617893048de3290c57940bb82fa02ea05ac17d016902e60be80b882d705dc0b5416782ee059a323c7350c8d04060bd810081f705ec07d40fd82f603f235fc7310df51abe39787228cf31ccc35f416582ee05920b4c17702d118fe39787208bcb1cbc38f44898e5e1c7222fc72f0e35116639886f887df1cc437a43ad82fa21fa1a4c04718ed0b860d6838f0fce09ce43487b2848f09b410981d284870e3c2d392290fd908f63f1838e846f0e3c3f787ec842f09b40ea8213a55e1f42104c4b90a3e47b20ddc45f0b5a116207fc237072a08f2023ccc3050a1ccc02380bd0e5e03fc329869f053a1bc425887350bde17c41f181a50ed63172023c0ff017a27dc02341178b5e170422e8d191742287c4454047850a03fc10480bd0e5e17042d783ab0732011c6638cd519a231445a586ff0cb61734301821708aa2e4411d8a1f042a2992023c0ff041217042d783ab07420e640238603022e06ec22e823b16d6091a0ddc0470c0603fc05e8213081e26dc07f8047022e06ec109860316d60e841cc833303c608145a78399074e0b340558aa714ee19dc445860914d1084e1cc8117008e180c07f83a10426150c199898a8427011c301840d017a1cd439985bd0bde003c98141db840a078a0ddc20918c2045c12180bd0e6a1ccc2f785f107c606943b580171429045e0238603022d04fe0a289b8827b222c5218902808f03fc10480bd0e6a1ccc39885c10b5e0eac1d3839908aa06ec2e585ef0be20f8c0d28047059a04f4287813f04761e0c50f82e1079a1ff441787ab03b6222c55e8491042a19b463241db98d227b40c9413f8b5e011c2e0820908aa072c2de813e827b084c0dd4047817a1ccc39a81bb0be2172c10485b70b5e0eac1d38399042e08ec023854f064e09ec13e81dd05a605fc3c440478376085c07f80bd0e661cd42f881a50bde0f8c2e585c1041216bc22a872f093a20e42588047053a1dac6348c6f18c231546018b85160a269a023c1bb042e16bc1cc83ad041203fc2e588390b7a127427383ab047602f439987350bde170422a85b7074209f40ed8011260604f40368d031a26011c4588c68842f172c2db85af074e0e64109854f064e2b42109c0bd0e661cd42f785cb01fe17042de85af093a239c27341bb8b8208242d7845501fe02f41d58399037608ec08b8783143e084c10b89b7041217042d7845507320e9c0dd8117059a1e0c50f827285c3346467088e523fd085e1cc83a7059a1cc43978217048609cc25883d10fee21cc40082e119ce27b45328a6f0d86298a170c0bd157a085463282878c9a1732139c0bd111631a44f69252848722cc63042178e6202ac54b86c31521084e1cc83a7059a1f720ddc5c1041216bc22a81cb0b7a045c09fc01709ce04fc6708d191a360e641d382cd18c222cc055870300e21c9400b888b16aa28542168a69048618fc10b884b11121f2209fc399074e0b3400b8aef0692222c05584350dfe33b208bc5e501ff03fc30081170ca21d1208bc2850b7a16bc26f80ff0c02084c10485c1074e0e641668117198e32546688c51054a099c05587ad08aa222c55386090cee29a208bc0ff0c02084c1cc83a7059a16f42d784df0412170408b813f08ba103c5758c6118d22e1421d888a827f005c08b80ff0c02084c1cc83a7059a16f42d784df04121cd4508834901562a7409f850f15d631846348c590c12490209fc6010e621cbc37286df065a192c1338c64822f03fc300821307321b0410480bd0e6a1ccc1d589d511860cb40f1823b0bde17c400b83e3034a28441a4876a81ff330c05e87330e5e16f42d781170b9603fc34e867909c103fe07f81170c06122410480ff022e180c13989c10b7a16bc26f85b70a92170422a80bd07560e6411d8a0f163a2a949298aa9042a12e45cc40ff8b8216bc08b80bd0e661cd42f785cb0e5e16f407f869d11ce138207fc0bd0e661cd42f880ff151606ea07fc5bd0b5e137c03885b7022e180c2a485c1041211541d38399102e16f42d784df0b6e045c30185490b82082422a85cb107203fc09f880311ba230421a86ae822f045c142ca8b017a1cd439985f1037706ec14241178b82045c143820b017a1cd439985bd05c1054605e87350e6633c4670851f02a212c4247881110e61fdc8ee4151817a1ccc397869d0c92345208bc2090b8216bc1d38399022e11740a883ef091219e416787a51a3632dc6948bab08762a1233cc0bd0e6a1ccc33c47a584122a2c2d785c108ba30f42de84df074e0e641678a11124226fc21d8b8d174e1ec45bd44898b5e1704104845d0b7a137c13989c1091234a4552888b033e) (ReplayFast.packedGroup 6 0x287a055c0ab0e6610e43808677191a34642fe9246822f1cd439781cb02a2099c986801b022e285c2348634822f054462e811703ca07443dc91d5017a47d2133c151022e099c10281e503a21ee48ea80bd0e6a1ccc2f881a503263172133c151022e07941338cde85b7479c1e542678e6a1cbc6618267085618d454042678e6a02f439985ef07c631740e5872f0eca0f3498e87f90c6217e48f28c2f0f8e344a0a8c1cb07420eac08b8a8b03f5045e0a88021003a2d4405e87350e661cbc2de85af0be206740cd811709ce1384329869e822f1be42e085af08ae1ccc39786a11a1e04f408b415185b612c40e58b5107560e6411987350e5e0e9c0a8801f169e0b4c2348635142e240c68741519986072c5a883ab073208cc37c85c10b5e115c16d84b119be02f4399872f04ce1a7432881510eae1ec2133cb5103960eac1cc82330df2285c16d84b119be0e9c5aa82cd04ce2c7443387570ec90b6e16d80bd0e6a1ccc42c86ec942f072c5788a1685b7072c5a883ab073208cc66f80bd0e6a1ccc39785c10b6e0b6c00a80b90bde11a41eb84230c6a01ac90b8d0318ba083c52b42db830a071416d426787562d440e5839904661be405e865b0b9a1274302854504ce317216dc5c105b51bb605e87350e660eac1d386ec96ab1cd4397890318d233443b2842b0c6a489a5a8c01b0b82003c16dc5bd0e6a02f439982da94e318045384b4f817a1ccc39783a707321a8497f869c96972b3408289a096870c2410b4b2985961a7a58bcc8104224c7453ac019173904ce09987350e6229d45314b0d8dfe1d32583c5430819239647280809577278c4e480d31229291e55d8a46960b10dc39d4b0389620f3a3f2c0bd0e661cbc3f24a7983e6061250bca17174119fe37f867e8f8f29e439a872f03a21f1c1ff4affa3e60fea53fc1a514fd1b9637283fa8c5f02f439a872f07560e6411a823308a218ba57dc1450101293605e87350e5e11243174a43842a064a022c731008a182c5268a4a93f317041d5801501712406397890113f22992480c72f1486240257cd32b0e4129363058a4c94eb182453a4a7994f2074a538c32d03c529363628a70948f291c39a872f149a294a57bc32703c529363048a4c82a3194432981511a352bce57e8194943f011c50f8af68f63011c1d583a707420e643d88af317124ad457bca170ec92bce5788af90eca31ba578c211041e2e123d8c3490f622be466a4aef80061d1a576c26f031122363fa888c871b18b4357417582ea1c9439187510f0a029c1c680f695d715842a74ae986b607fa573c50309f60f82570c6570a8a126a56fcb2107992b761f185f295b310d41fd4a0f941e1fe2569c185030e079413f8a0091870c1c4614ad18b2a115255ec4bd10892ade377932b25d1262e14e898a95630bec556d25d03a52aae94f83fa955312c4553c545136d2a96153826c90cb07944324aa18e821d240874a9f86aa093c1d74a138dd21b842b28a1295372d9c5b183ae952f305c60a83ae952b001438142138c9619ac3734191842606940c847ed854a09a20c8c1910f4e1ea48f2921303a21fb41344a93a4ba0742389c659051a1c4a109c187030a09fc0f2826904260742530c4c114c12a46179850701f92a2623d8a8584b6191a53fc27f030d29ee42e87a894ef0a440c34a6f83ca0612536c4bd05520372534c4b9079d299e96a870894c30aa44224a5d852209e252dc1c30526061a05bc47d016d293e25e8a4e94b31efc3e987f694ab483c59089b88dcb1b944044a4f854e211251dc0071b2526e621a91d313720ffa51cc29d04f128d6003873c9457484c3a04a25800e00346b04a218dce1b841c086fa942b1ba436f83530d7d284e1ac86be94230bbc33c4a0fa3ca074a500c1d313ff084c13549ed8b9e0b562fc89c285a30b541c982d093ab0c1c39f49c1801a3c824dfc2fb0dd11e662bd87989373143c25889b78cae12724d3c0ad00cd265e0028740931709fc134493b886a0fec40091e723a524d623d8646924311d4323490587fe23fe952848c91cf047c0bc813b0b89239621787be91bb4c5c24546e5a4be0742371c6e50b961b8a46dc21103a1231e00f8e92918b0aa40cb48c3854a085a460c797071d1f7e3cb87de917b0a940cb48b3841a065a3c1c7830e490bde2f985ef05ee22c627f867891130bec587487f85f6499a43ec2fb165121ee004874690e7143c1fe4869841a0742432c1a50309216e21b91fd07f5214e1e7884b9912122a422c0ed000a20f606d877d0e8120ee3a387d304d120e638d883790120fea41ac0050e351c4e18a827a8de7192c2fc86e90dce1c4c37983ae90670a4c0d98186906309a4060848a905f11f405c482990ca4cac377482786fe05aa410c0050e8d207624f827f0ce1205e0038d72901b12e425e8f98900708140e8405d812e000c39e873900b91ff618382468fef0c1c3f7c26b03a61fb613f81e503111fae2fc85d925e51e8e1b787a28fd31d4c44747e785f607523f1c659065609ea3f0c6a5079d1f7658687028ef709a43bd80da8fab148424747d1886e0f423e5c685091e1bf428786e88f3305bc3cc477182e61dc23abc6071381082e3ab820a8f9313cc49d47b38e52209a3d8c04712691eb605e8a2a8f4b0bc495d46b18e561ac2383c7270e0d1c263938708814705d405146ad8e56))))) (q (q (q (ReplayFast.packedGroup 6 0x16e4211891982fa05e403448c9919200c448c4c598e1a4c5262ac5db044e18ca628c17d02ee0ea41cb8093003208d2626c4bd245d3126074801f09bd30f625d82a3245d30ee1f181a50be930ce5cb854316f930a61d2839f07520e5c54d854316a5309660683e51655307e359866e9837175c60bc6530b99305663a83e51661304e0be817702f2024c2008068981f1e1405045e18b7e16c42ef85e109cd302e35985f4980f01cc5c04ad58b7e16e456a4c038e6e1c0a133c3e504cd05760ae8b0f17fb04742b381408cbf17c42f9850905ea080632f86790caa0a620fec1fd073a0802546c437164913a6126846f109d03d617384f901ea2a3405344e589d216ac2724bf980e60dbc0ad4bef85ce1ab20b4c65b17f209f4953837902d213545f74bf98cb60dfc519816917df163424e41f983ee07e40234bed8702164434c86ae8def0d6437b4be98bf611442054be58976122a5f0c1f303c12f1e5e38be1087210ec8a24be1a2a610dc8a54bdd870e16640b44bd98aca11620ebc1ed03ad2f560f081e303e207b41118046978f3b6c76a84351dad2eae0da82f5030d075e0f885d5036a075c0d18375030e0ba40234b7b83e62dea5d3c5d1074d2dee0ef81e10b6e2dea5c6c56f17192e862d48428973b162c36d85e49733180c1c2837b03c52e56301837d06ea078a5c8c6e30dd2192c35f4b8d8e5e11641a981e096f707cc53c8b4f16f60622482c51f12092be657c86ee96f70d345bd4b898bfa077a5c2c32d02452dfe3018a1f03be0ddc5bdc251008d2de62b8814096cf15b40a04b5583120bc40c241c1838206125a8c1c1030d2d3e0f98a7905e2062258ec4fb09cd1e4e3c98808962f06141aa818695e306d40c24ac78a3e123a55bc1f124ea0d5c0c44a9f8b2a18fa545c4d70d4d0e362ca838c950303b401e4a758a8226da539c1e3069e077a52bc21b04b6077a529c43907fd210e42e884294a30c640f04a4d89423c8208cc35102324bf2523c2eb142d28ce1bf80e51447164c0b5476387fe1d8c04048cd8bfa233250fc60303c1285e12b834f008d27e60da85d50be926ce1e98456935f05dc0bc83270239257e25d91ec92070e7c1d481fa92030cc408e48e78cb61262466c22703c522362c98164911703741e888678f021ffa42cc4fb10a3163c05e47e58bae1c3434e47d98db609f23e3c54108191eee32c827a8f4b0de42c6811b02cd1db632c82788e770a8c57947358bfe1032399c68f14211cc62fc924e8b4b16842d185a50d8a0da455b463d89b6194c24c41ab8c7a08dc15081aa8e5f0d7422c46f98df2014c02b88cc8df3257c02a88a484c3098405d45e38de6178c2e646f38c36191a33bc64708b2178c2fc8663a5e61afa317c66306b217342fc84588b8b194494545b783be0ddc0f043af8ac615a424d43a180da01a412c80b8873317ec210840a807f00fc54f4345807e1bca19cc03f11cd0cde01f8850850b00fc3ec413d807e1e9205ec03f0b89011e01f83ae808b0cdc1c88338807f01140239237007d011e02280bd246e4afa01fc73b007e01142ff87310e5e0e841cc86df0dc2151c1974045808e00fc02285cb0e6a1cbc05e813d0c6218bc5268284827b0114683864f068a192409e876c8b5f143c1d5c42b081d0d1602287c71a06344c37f8d0e808f01142e5803f017a1cd439985b70b5e0eac1cc80470cee1be43dd865b0fca08ec57b854d068a4a323f2c01b008d1eee37c8d13008e19dc0228d030f761f1e3248d068f77343c37f876c8f63143c94647ad842a476a37cc021008d16f65a58a0a8267041c4c44045807e02f494e803f017a4a1c6818b17007e01146818d1319021ccc39885bd0b6e0eac1cc86f905f60c3460d813d046a04cc3628a730a861eec68346f98df201146818d13190216bc1d5839903aa1ee48ea883f0f5a288c68786ff15c6007400c8b9d047205ac21d890113f2330a3d6c0bd1a061cd43998c5d0f5a2fb400b8b9d23d2290a3d6c197053a0aa43f28d0e8ecb21940e746f9808a340c6408d1307560e841cc8ca506620c2452382350e661cc437c8d06808b340c6898c8107420e6439d8ca506620c240228765042229d23cfca2b04d91d9621587648eaf1d5c52847659902344c18480bd0e661cbc0ea82170f720a7441f869f15c6343a3abca530d86292a022cd03007e02f4398872f07560e6411a931d14a6294436185cd080a011239dcc3b240a341a31bc63703f51bc6446884e82671bc409947018806173237cc79f0cdd1bb621583cc8cef00fc2fd8a4c8b8316141b992f888d3265c1eac77d01ad0e9e32892be8693151408f420b927a26cc08489ae82a3180419681e0827b2a2c61d4117861a0752055c4350e7500fe08b803f008e320201fc0bd0e6a1ccc010801f007e28cc5a7403f817a1cd43998a33017a1cd439985f1007e008463483a70732007c169801b170a337c39a872f08d2222c3d684390c6a318201fc11719be02f439a8733031617c42f78151003e006c1ea83d7007e1eb45a78d0f074e0e640c58b4f05a61cd439786350b5e05ac4458903027a2fbc5d082a901562b1a0a8c735017a1ccc2f783e30be206940c58117008e0d240a8801717ba099c646820b169e1f941e5c4b1053a1daa133c4c105521daa0a8c1170692011c3998735017a17c40c585c10b5e115c3d68b890df2) (ReplayFast.packedGroup 6 0x5f445f82ad014605b40bc839f0b720cf4050838905b20b9c16f89d11412271c2f48a0708de1d5c04f87850cea1a3c502857f0e0e223c3a982e10fb7199c35f478582ee05e40828757013e05f445f846f067e16fc0b6884d05c2282c3718d270dde220444187f50ea61c1427447578b7e16c41cb868d194e2842050c0d3020a05dc051817901420d941b18369137a274404f81990de61a6431287570ef316c41d283970bca0b3432c86e68eaf1c3468846998b620ea41cb86988de70e7c2dc84590d8f091435f46998d5e18fc11a86510d0f180437343018b860ea431086468143034c082833d02fa05dc45f80a302da05e41cf85c30b720ea40508241049a26f450386f30c8e17ac30386230c4227cc4fd809f172211b42c084590e120b843f440a181a6041419e817d02ee22fc19f82ad02da02841c7878508d614744f983010bda282231bc6ef14150c06069810502da0cf419f83008a3b00c423680f70a2b04a4054433d82ee1cb43958a070bd22822069c2ad02fa05dc0b68179073e16e44a888ab06ce034c4d086bf067a199c332896f13320cec16f80c109e62c4c261895d0bd2267412680a10f0a03dc01885ed131d130e0178249181e03da19ec17901a62684156899f05ce13e40bc899f0e5616e41cf84590d7e192c0bb895106ce05f4455816d0b860ea439886b10c8e21bc4ce824d046e0cf419d896112de091437485c70c0218da122c5b1072e1b4c2958ca681a705dc0bc895106ce05f445582ad0b861bac1a080d3133e130c3718515048a0904126896112d626743108a848a2b13e4173872902da0c02261c0a31a2105d632a827d0d3220b2069c6eb055a034c37180a302f205f4455817712a205d45a38031005e263c2f6895c82eb003c0088ba9028a2fea069c6eb0b7e16c41d2839701a61abc2f286790bf2192c37340d386821ca4375817702f225441b3817d11560ab4051816d0b860ea40bd86750d0e1a34345897701d2033c16c8bfb0e1a1b9c3238601133a2f6c1268307047a1f6c15540a38b6205dc0bc839702f61b0405185e50c7e175c0ba86870d1a1a2c07484c30a2a0c3415680d3020a266c4bb80d50a39034e0bb817b01d2274450280d30a3b4a6c5ed451582ee05ec07489e515862a1c06a8bea89871b042d883970bca19d431f85b9073e11640bb816d02f61454291851d0d8e1d440998729122e041c3ab8abb13c613bc39187790985245e0bb817b01d205e44a289710e4b033c5f546c782ee05e43634175814616e41cf86c108b205dc0bc81750e4a1b1e08581090d8e255a392c6c10b620e5c2f286750c7e05f40bc886b0e4a1d5c08388a308de119c4c2861f12f91c963928750921f05f40bb88b5049a279a435c17702f227a40838986826705dc0bc81328eaf05f40bb88b508de119c4f3861f13bd1d460bb817902f6242c08389148e4b147428a871d82da0892361c153025203ca0bac6c10b620e5c05185e50cea18fc2dc839f08b205d41868d0518fe16f62fe852a85c304142af8a0a855b05dc0bc817b122e041448742258e560b9c27c92dc82eb181c0be817702da05e40bd89e511d62b344c1893115961ca42af82e709f21ab4435886d0fea13a4564861f1572160c2338752814716e41cf86c108b205f40bb816d02f2170c0bd809f0e4e16f436189e511d62b344c189310b0a157c11282ad048a09341248241146e2b2450c8757150a17a42f5862315962acc55c84f9006211b403a872502ea1d4409480a2855b05e44c185b9073e1b0422c8acd0abe0d2c0bb89e50b0a0dcc0bd893102fa23ac393816d055a08dc43782e115921c7456585e7156611b427b82428e3b05ec49884f90d610b860b6823710ae05f427488ea855b05dc4f2858502f624c40be88eb0e4e05b417182e714322b2c2f48ac908de17b44278ab310aa13dc3a942258b720e7c360845902ee05e404f85bd0d86260c566834b13ca16141b9817d11d61c9c2e183a90c0e191c564860b049a11bc3ab822502f624c40be88eb02ee27940b683a9072e08d411c807119aa2a1c0cc8a19005e0b8c053c0a70ea21c72112c5b9073e1b0422c85bd0d86170c1d486070c8e2b24304817d11d6093430586ff02ee27940bc8983159a0d2c2c2837302f624c4393816d072e089411d818b05c228640cc8a87019e0b6411e87db05590b86126802f05c60b82112c60702fa23ac2e183a90c8e2b24126817913060d2c0bd893102ee27940b680710036089466a8a871982342c62d91db15b6328c06882c317d5335606782d91182056a2dec17702f21b2436285bc8d8705dc0bc86c3026704cc4f54cd18bb64a02665c2e905a5331e1c286290476177c3574cc3849e080a65fc56725f932ee2508f2a85e70c4c13d410185e6141c0804cb78bfa18ca659c2110c25329e2f287310d5d3296276857d0b4d327e301840a84b301945bc40bb84b202ea64bc5fd045a078a3b1c439042a1d8a472c8e503a932562068471081d32462b18426991b1d043a29213019604241354c8588722f9a640c327143d31f62cc85e498f32dac2a18c778b961272639c229043a011a637c27b05d209f250ac5ff1429291e1ba8189148e061a42cc4710cae0ebc32b89b710b2126a634c4a10919319618f82bd04f91f7e301839106462e645c8430f86ce0c3c3ef815898c306d42f94c5d8b86)) (q (ReplayFast.packedGroup 6 0x279c487884e825b1abc31f86950d2204b42ff85cc825b16c42e1845509ae335a069c02702ee02842bb89df017e243c2ba89e30ea202a443584f905ce05f445a8179128a16c41cf85c30b720e5c06986af0c7e19d434886ad10da0ab44ed83d315a217fc29586bf0dcd034e013817701421d44054886b09f20b9c0bc89450ab6028c0958133069604b205fc5c30752187c32340a9825e05dc01380a102f2034c05480bf0aea15e44f182e1013d04be0bb8027014605e41cf85b90e4e1ca458c809f0d8e27aa054c177004e05e4050875109de13dc4f189db05c2027c07a85e7121e05dc4f380d302fa22d41d483970bda26ac01782e301521dbc235827310aa06b4427818b0c0e182c30489b513be023e047823a81eb05dc0be88b502f225142e185b9009e014c21489dc81a705dc0be88b508de11b44f385e713b502fe050817702f2009c4a2855b02da1d4c44180a102ee05e401389450ab61d44051817702f225141cf85b90f6627ac35f866513c202fc5e2402781421d440be817702da05e41cf85b9020e15ec4518027013e1c9c069898508de03d422c86bf172217fc097886b0cca199c4bf896d0aaa13cc06087211782206c29084a2825f05e4050810701a615ec0bb8027013e1c9c2dc839f01ea11645c885ff0ea20b9c27c817d02f2228c4c2846f02da170c2dc86b110da1d4c2ab842312f503d601380a3014d03ce378870881a7009c05185c30752191c09580a78dc63442013c17d02f2028408388a302ee170c1d48027130a191c180861f12c6024c0398b9a804f05e405081070ea2028c2df85b1074a05dc1cb817b004e029c435875705c225c407480cf17f61c3407b40a78c0e05f40bc8107114611bc126872d0af61d440b684f9014e05e42ac812b1311009e050810702f2009c4b1817d114615ec3a885b1072e1abc31f80f50cea21ac27c812f0ab2262436980f317de1a5434b8863130225c43e280d517f1009e01380a10af6041c3a885b102f20ea41cb80d30d5e18fc33a80f510d613e4097855913121b4c0798bef0d2a331c34b8863130201c44b887c501aa056a097c0a10ea205f40bc8107114611bc2bd871c81eb05e4083875102ee05ec3ab82e112e203a439240d382fa05e408388a308de1cb42bd875102da181c31286290c5a25f403a80f301a621ac3ab82e112e2260406784ef0f35034e27c80d281e705e41cf85b90ab215544c4897f0cc21afa069c17d02f2228c237824d0e5a05b4053c75310aa213a013c17d02f2028408388a30ea2028c0bb838b06e6052c0a3836f06d6027c4b1897106021d5c4c2886b08de03d401780270e8e256c3d586f30332063c34c8c6d0c4a1c343bc40a182ee05e405089e501e62b24053837306de027c1808a4a814f05e4050898302ee27942e183a901e62b24323812b16960d2c2af860702f624c40538acb09f20b9c069817d11d6028c0b6812f013e1614384888f11221d4c11b846704822ae43118a4a825f170c1d4864702fa23ac0bb89e502da0c0430f8a4b157209042c18467048504b641486b082570e7c2dc84590e621afa079c17b014224c40538acb09f20b9c0698179130605f4475817713ca05b41cf85b907520934237814f1696116435f864b025a03cc1a18347025604bc53e8a2d153200940178a1902fe1bd40fd85d5257d04b60bb89e502f20dcc122809e81e70524237824d04860e3c096813108d625e40a9814501e505261268148829f093427c82e706960cf40a4c14f029a05241c7846b12f21b0a19ec34b0abe11bc12684f905ce090c2d3814b028e01240a981290ee1029e06980a102f624c40bc898302fa23ac0bb89e5014616fc1d2816d073e16e419f80a705c60b6416f8a19150e29f42f487571592027c2378585067a1afc33c85ed169619d4559855f09ee170219ec17b126205e44c1817713ca05b4334866715822d2c2ae84f315f1034e050817713ca028c0bc839f0b8616e41d4872d0e4e1ca458c8ac9013e2d2c36986470c3a198a053c0a107120cfc053817b126205e44c1817d11d605dc4f280a302da0e7c2dc838f25d225e4995833d143200bc3e48ac101a61afc5a5855f0f650cf60508389067e029c19e438982ee27940bc837306d6027c3ab8a86867f05e4050898302ee27941cf85b906860d2c53e87db16950cf60bd893102f2260c0be88eb02da0e3c15685ed15650ab64bc846b09ee1472069c6651696157c37740a782fa23ac124824d143217a456440a1814605f40bb816d02f20ab40698105067e22fc050859d0b46168427984ef09ee13e45018a0513e6282405382e1013e0cf41c48237049209344d685eb140d0e260bb82e30bda26b219ec5bf074a05dc44888850e0e19d433c86650c6d0b862df85b1074a0e5c34580f7994e19e2053c17702f20d8c1b489d10eae027a050c17701a604140be88bf067e0ab4051816d02f202844d6802f04920b8c170809f014e281c396846f067a0d8c4e88757141203dc054876f25b61ac207bc2e3049200bc09480f70f0e1ed43a7433d85c60924017838f098611ac28a40a782fa05dc45f816d0b860ea4323861f060227ec04989bd08ce27f41b28b11014d0b8615682e302fa05dc08288bf049200bc19f816d0b860ea43938369098608dc1c78129112211ac054859f08de1c2450386070c8d02860bb80d3020a) (q (ReplayFast.packedGroup 6 0x1bc625c83d08ddf13ec25446d38b5216cc27046c780ce01ac2b892fc83df07bc0f046c389f202f4220840a8d63103c20585870ac61532356c44709f11a66033882f00d907ee1aa81fa8d2f05e40be80668d2b0d34173469189f612ba33bc1b90345199e16081a28ccb0d541a68a1e8cc711f42114661a45a122a32fc37d007d18de2dd84e68c5f0e1434f462586ea011a27cc41f09f1188e1f283ce8c3f103c64a88508c3b16a42d584ae8c1716d42dd84ae8bdb16340b245c58932171424e45eb886a3bc22f1c38302d517162b084ae8b83190c23c85f68b4f089c53945a588ae16242c7838c8b471bf434f45a18a420ff22cfc2c104f1167618691cc8b370bec171457b8ac215a4206457387a216bc247455f86520b8a2aec54106d62164207455b8a1e0e322acc5212421154e40483fc895b0c9c13d44ab895a16cc255455184da14760cb81db85f6076a28dc29d0d45146621587b0844b07d411245158616148c91744f9884202f227bc54d004d13be1858523247d13a640c8768898712ec46e448383de087c0ef446fa62e12320d5c2d7035511b62e4865e88d709542f1446788c632921a2c0270689109e2fc85c481431744050409f8ba2027a1c6c65b09390e2e2fe8c54871317e462c43738ca631921b5c5ff0f8d0d96328927c86bf19443f2435b864e04921a5c603081904be1bd812e84b30d6c12c4347870e31f21a1c4ff0e6509862418260867f0dec5ce433d8ade1cba180c60303c50b9e32d827c85c7196c13d42e18ae60d7a16cc41108150ab6287827389621272126c64f14b909161ae82418ad61162112c60114a1082e1a6829a835b10ec10a8ada83330e541d182ca831f154c2d4855082a713041e7414f8cf61e9a0a4c655058609e20a3c64f0ce104ce1278232826305cc16f92e8825f1b6c096c58b0c7d04ae2909318824348943bb80008213177c2e640f58dce1b8c328838c81e705f40bb89fb11fa01cc52f40d38bae055205fc653251102a62289284814f0ea41cb82330bb608e2052c6ff0d09028e0e28184804f05dc0bc8121004e3062050c6b30bdd027e35985f08093212c1e8402782fa05dc0bc80a30142009c0858109113a01244a9824d08de029405386070152027c1b480f28153029c30380a502f20284013810b02fa05dc084889d0092254c237872d02da0e7c2dc80bf0b9e13a442a87530ab215544ab894d08b21afc3698660814f16c41cb80a70b8e02a4069852b0d5d034e05385c7014a05e40508027021605f40bb8109113a01244a9846f049a1cb40bd8907014605b41cf85b9013e2e441b4845912ae15641a086ef110622142ea85d30ea608dc6368cd309de13dc17182d90ed502a605380a502f20284013810b02fa05dc084889d0092254c237824d0e5a05ec48380a30b7e0e941cf85b90d7e034c4ab809f0ab20d041b480f509f2174433c8954814f028c1cf85b901521afc06980a681eb05dc0bd8179120e16fc0b6871f0486221c16c82e70e0e250c4aa86751421034e0bc80a1004e042c0bb81090b720e7c35f895706821564052817d113a01244a9846f0e5a028c0b68af9017f05e40bb817b120e13bc27c894f05c22552054c0a502f20284013810b02fa05dc084889d0092254c237824d0e5a05ec48380a302da02a44ab855906821bbc441875309e613bc27c894d129e255433482e11282027c16f85a4815302940bc80a1004e042c0be817702122274024895308de1cb40bd890702da02a4333866b12aa253417384f90aaa166a054c5b9073e116405281790142009c085817d02ee042444e804912a60934396817b120e028c0b685c307520e5c4a0833b05be02a404f8b9106d217fc300838f046e11ac44887090c1624fc11c807102a6013c21381ff1292015410540a98b720e7c22c864b0da61732052c0a1004e042c0bc8177021216c41cb85750af2146c28c8577129e027c4a5812d02f202840138109021605dc2bb894b0af2027c1cf85b90c4e02941a0833b12ae250431786be814b009c050810b021205dc0bc8579013e15dc4a5862d127e0d94303817b120e15d44a782e112aa0b9c0be889d0092254c237824d02da49ea024c0a1004e0424085817702f2170c1d48647009215e42bb809f0c3e252a024c0a1004e042c08480a5009205dc0bc85c30752191c09589570682156439480a302da2be2052c17702f605e448384f709f2251c2f389548093009c0bb80a1021604240bc85c30752191c095895706821ca4303817d113a05ec48380a302da167c233846d1296251c05f86230bce027c49f895506d209041738a66804f0284051817d02ee05b40bc839f0b8616e41d48751004e251445a812f015221ac17380490b3e11bc233846d13ce277c4ed8647017e188c33b8607013e26d4099837104820d2c533404981421d44054886b09f205b40bb8179004e25142ad812f0092027c2bc875310da0b9c358404981421d44054886b02ee05e401389450ab616c40b6839701a6012435786750449012609780a10ea202a443584f902ee05e401389450ab605b406985a7009205f445a814713be04c418089b5048201dc07a80a4826305dc0138607025e02843a880a910d613e40bc89450ab605b4069875310aa04c20a3c607025e02843a880a910d613e40bb8179004e25142ad816d01a61d4c42a80bf0263) (ReplayFast.packedGroup 6 0x277c13f895321ca1dc61858770a1c3465c67090e0a1db43b48938961084e4692916c1c5030d48a62e882a324520c1c66f80072276373a914c3a7222d0d7e359835e8d9b44146f99141000e337a2d1c6b30c920c2c29185d10ed213bc409881904fe21d43ca8c1f04da1bac14e85a30d9923ae185852311d51dc632489df1dae09fc375826b0ee21b3a309c61315b9489e40c9218a4430a94459514b9386452a90fc4b91f49486e3008978a433143c634429385262d4290bc4b92101485607580e88fdb49540b9c7ed02e61cfa644cc89079d2b768f391d5079a2b740c949418bfe25023f2c5ff0fc934a68f184bb1a522372906c2a91165212e0a28215109539863be810b01b933262ef83a696f7426c6648b7b1cc1482e2e892c28cc312e4330848b102220648ea879502e61fb2341c68307c61aa42fa4c5587860eec4318f5e8f9f083c3b24171840e090a063c171018d05ce13f826518a9031e0b980c68cc312e4330873e8ecb23e413f826b0f9a1f3c8ea91e50eca064a47cc187031206940f288f903254826301910ea40b13ec35151fda0f6180c85151f5830e06240d981f88e5341d4301909482df05bc0b980d684bf11ec12f46cb8e4e1ca436551ed8a3e10d44af51e98bea097e12f8646a3c70f0c1dd8862877349ac91e86f307722f928f0c27f0195477628c848e81a717ec0694b0d89722c3260fc649183d4746324929ca39f003456051c980161c6a89dc24714df07145374ed78c921acc3364e7da23a3f6c66f90e09c733f7448b8eec821319240844515a13a20341538514989b0a9c6264e05854e12f45284d618bf6191a694c3b70ead349e32a85d125393496291852122fd34865cc84889a3712f498c4d1989421d4268ad1690bfe4542689c0071385343e2c8845e9a1745a4683c51f18d1340e32785cc99f7081408b4cf983ca2ab2678ca2b13a92b760d28adc99df09fc0d2921a99db0bec39f4ce79d6e4b047594ce186161e7a66fc3070f3d336628a8a511d8d335625e82a70e824c643be921301ba042c5524cc7854e12f428a4ca58422045a309c63b0c25323657e922a98fb4b2491c4c65854a48aa62cc00d0e35315691a8186981f17fc9794a0b897a122c1518a0a97f703b406d4bf9882e390a5f7c3f7078928263a387ab0fa628225edc54b004d29763248a5c973b06d40c34b018546083c5804b4b800e1d1a47fc1450225168629088ff0b412c661838b4b12b636b458c90fc96970c1c8df8b191bc91e7e151879e96870c2c58cc52312612c4e1859138926328d43a093190f22484c4984af984220752455c2a311552b46184879e91570c24455481f903e1312566c84f23862b2e98b8768959314845f34ac38a3e2b0698b8c689573083c92d49578612255a559c56d09512a7e1078309102913de1cb85b9073e0ccc27b4a998a4243c2543c4171c4529f62c8863e92df0a9c4b74a5d8d66277c337856b095129460a28a0394061d02525d13d0c9644ea51bc29d01d128b6291830b122f051448b87409147228c34e4a198d6602842fa825f1241282e408881923aa1e54504c19514fe1fb2503c00b0e8d28160058e7c94071df406e478f86161e3a4fec85d014927ee2ff840e93e7084440a49eb8b6a16b423c854d081127a625e86611549279e837864920d9279632489de826b04d444849c3841e1d1c3d587bf138527862ff92c293bf1acc33849dd84da276e10289d185f60c023fbc76910261fdc40c49c7841e270e0e88865032526f60f98188935b1acc34e49ab8c02078a4d0c20d1685267e32c927e933b10ac64f499b861a256a4ccc52507f91fbe3df87d30fdd263e3598189048b19c4122866e9313011c639898786420772403c5ff100d261632c92be93070aa40ca497d8bfa2dea4bdc37b0d5d15be2b7842892f32dec0f9869692ef07c44b8c29503111fde8f287950fed25be7c782a3204d25ae183830b2105258e2ff89c292c30c1c15191d892bb0a8c580495ba4ba47324abd25d24cd255617d826c92a70a8c41d4951842a02024a7c1f30c1a2f824a6c145060e23924a3c2111345251657e8a42909b2134136480383ca200a4a1c127019525062a3840c8f931d1c3e4493f84222a4a498c11301aa09b248bc749022518360ef82fb0c19243e18391cc8d5b103c356840c920f0df411948eb828a4b2a45fc2a3245515463d587d30aa122d618591209157083c8ed48a38d460e0454f488f854e0292442c43717cd220e21b91fe91030c240ea476181aa044a251c761094521be4048ad885db0bb407c486b801621aa414c145105121b638686e88f871f0c353486b801a3812431c6f319122f923edc747060e1f6a42cc00b1c712156005800d1c252146005800d1c31213e2508f7680fb488c03e484d82261e243e9484ba5460f32417c4c1054e222a416c43b042a268a414c4c101b9206e0068f1c8fd310ec108814511c91f962a3840e8fb71efc0e947c98f7e21a23e3d29501011f0e37e86148f6b0a8c06e877d25a61fec40885728f670c1c0e947b1964a16bc98c479b8612074a3c3c7ff103215ca3c2c3e507991de615387c28ee31e5443c476f8e36323440c848c8e5f1044397475789761f723a9c32903c11d46290846e8e9f12ec1e84733841e2a4a397c1e50e4b0254035471d89423d8a384c4bb249a2f92379c4bb079d)))) (q (q (ReplayFast.packedGroup 6 0xb7411e4891864e07723d0c7a11121331e327829104f2291c13d46218c9a126a0cfc6b30c92177c00c819f03361a7c04f8621070a095411c4cb784d21f348f3815298ab1aec4fc447780d211dc04383a096f717242e3840d093612742b48b4389f6187a58cc41707f92a061bc8330945b0ba4177866e9433148c48b49db849e276a4f5c20d042a44424f4ca850be5092e94a824a93bb05bc003800d18aa00546b449a982860202475c571085105be0b787a98e7629fc4a947a38f561f4c4ee819682df062c694816e8ea7174450c47298b061e8a33dc47313d511ae23f846a8b4f0014540455d8bfe15722cfc5fd0b4d0e9e329859e86c318043a9416f82de425c00d895d041a3aba0b7c8eb004a0fd439491fd02de41ec224840f0a1e346c85b85bd217105be83d801b216a0a8c1d38025025627a410a88bf23b61eac3d387a905f61d743bf923d0cf6484c180816f04d2093c11d833b06c20e4c5ca838303924034092850f091e31a424683b7141628b44d480d1007928b60d481a72599282e39687270c2127a61518e9b1d66174c2958ce71d6a12f4052885f10c21dfc91e879514da123c3b8826c93b704941c1823a8d8708544ae46ad8d8614fc356472987ea04ac066900720ea1ca401189db13d211441168c970b9e4a3464f8cb714e6077c08d825b0406018c04949e9a13e0a8c0668263090a426484d852b09ca0b4484e84bd0dfe348455149db8a8e1f94196898b811a0492498c4b107c60f82475d097002a367a19bc3ed066d207604087718a1e1dbe17d86cd82860492361c6ad0a6a1b0a306c20f1dfd168e0c48cef03091456106930a843f087c02344ef840a26aa1d3c6030c1a287a095cd2909de04ac006800707860f042d08f5d002a376a095c12b004213bc2ac91768257145409583a70ba6168c960881c8b47168c2acc751077a15622d1c4ef0b4643bc66390f08b4713bc66a879f061646b21d3c12b19aa4632095c51509de17442d1812b074e1b348748cdf22451b3609580cd247d04ae498864909de00548d1812b1bd5168e28a84ef019a168c366923f2452436a366c0cd247e42522d1d0e51a4a1dc48bf45158a2a00848c5451589de145466a92468a2b13bc2e885150b460e9c6d890ec8b4713bc91a919e8a2b1744277917b246e4692277cd290a2a13bc2d1800d000e0f0c00c86cd24d200847b288eb1a9d1b360108dd48b47145401085150d9a49a42d180190ede46647028eee8edf0334291830b189a38e2366c51500421b342d1cd290ba214544f084ef0ede001c1e180191316168c6f5498b9aae23ac6f9476f8ba214544f0802124822d0c8c745159a5213bc28a876f001a001c1e18de71b3e3d7c2e992571b66282c930476f8a2a276c3b7898a93b714544ed89e90ba6006c96087fd145a12f41538cd8945b441c5168ec493d31ff466a90e293b71b3400d87fd2206381476146cd99aa465228ac4ef0ba2145400383c31bce168c4f08dea8a2b14542e884ef0d9a278429585fb163244e4498c5230ee11b3628a85d109de033473e89e10d9a148c1858931246114562e884ef0c060e9c295851513b6002c00389791a7d276e870801b13b61ff657e87fc93b744145168ec28ffb0a8c3cf89db032d14566d1909b2186001c00d8a2d1d6513be009851509de27a40e28187030a07943fe800d078600548c68a0b1e651ff613f8953002a494486482a70ff9262e66a898a93d313bc28a802516f60f0c00a89e91bad2dee0128515249a13bc3b7c76f103b3354929476f99aa494228ac4ef0ede20742ea8015253a1454325909a8edf071453c818704fe005472f8f5f001612843b7481d8c0613bc012881d00160f0c6a09096903b13bc00a906322764272277c01316f6174440e83c324f607140c389e1030a09fc0f284ef24f249f2940c47f150949f6882914105461ff293dc015212d49de1839266a49b493484d481d8ba20334131881d0962005473e86490d661a8c34e838105960ba45a89096903b1744012881d038a061493b92798d6614ac04f85f508fe096c6b05277819a48c473e481d804a49dc32486b320d2254c40e88dca4ef03349268e7c96f7174430183a70a562dec009927696f7002c00a8b7aa4ef0054870526f8a464c62936c47f09fa0fca730c2a309761d0498c8e610f3d49a62ea8c0e93d327a41839074a4c3303c79d5257800e003400a8d6ea4a7494c866830724ae43bc290891700363b1292bc3070ba6495c2918c0f220d495e49889dea4a7337c89b524383b62a9289dc2a70e8e1eac3e99243032d447e00a8da49a83006c00a8d41097a0a9c4f4848b05f6204418092d323aa081406e8145118a35226a0cda512f235026ebd0e3213a447c6eb82a3060e44ea928d0e319be447a926c0151b45491e8d5875109423dfa918d24719be48c2923c0151b7d490e4ed8aa49b67148c1858769189a20643ca826d0546277e00a8db29317440c66f913e8a2b033428a909e82571acc2e88b4b02561d443e984b1093e1a8c4c589dea483004c6e8523f8d6619442e8826302561d44258849f25c21a8c4ef870f05d20b2a6d8c5210ba200546d88931074e0c1c89a4db18ba236c466f83a71b7d48de06683a71cf948d63a8923509423e0291ac52106161e7c4989231802a36c23b8c5a3093e1dc28d2d0e121cb19242908751093e) (q (ReplayFast.packedGroup 6 0xf7e0bc85c3002e0f7a926c6dd2482150413183a502ee05e42e1839702f617542e885cf059a03a400884b1002e491e91b83df87be0e82920c6dd04c605f40bc839f072e009c918832f0666195c4db84b1002e004495f83b90b9e4a341ef8069246f48dc91fd103164a0f9491a5237879e1ffc099871aa46305dc0bc811e958b1b7413185b1074a05dc0bc85b907520e5c0bd82cd01d2124c08e91fb0a9e4a745628300a3f70ea41cb92bf158a26aa682c4370fa247ec1fc4955a6321d1c28787d312aa009a36ec6dd1a091ece2ff920a8dbb098c2df85b102ee05ec91887b302ee05e408e811f246e1b74295523782ee05e43d9811f04c616c42dc913b0d26152291acb1f08762d023d9c2630b7e16c40bb817b0f6648c69188c488f67098c2e884f713c24b043d95231874a0e5c00e82cca453007c66051d78a1e4c628d2c50f08dd28ae515826aa33300343a3513b89ee24060bb8179073e0e5c48044f78b6213da888cb4509b62cea882c6170bdd252e26b85c4919f17a431a48cb82fa05dc03c8097141901e60be8177119e252c8828057115a01e4465510582fa05dc0bc88a100f222724a5c17702f2015403a80531279233e46780531295233e0be8179119e015c45350f596360f945ae50ef839e2e6a67fc43904222b8a62ec4bb098233da609c1b50baa068a44ac005180500b615182a9196100a60be817b005a00a444a4bdb8caa2dc25d6c437170528e60d2817f14720652558c869146f475c45949a592062694558496782ee05ec8f391d507a2065c2588a36929705dc0bc896700e6252a481c5b1073e16e41cb8902961347549064ab18b620e7c2dc83970662152401347b38b620e7c2dc83970f6528561cf83a903fd26960bb8179073e0e5c1a4890092070cd42a7802691b30e7c1d48c5d03fd03ce0be817711b203ca44dc5b102ee05e42dc811f023a0cb42a447b3865e2f6a3cdc43b07a11b6e11a85c30b722c2461c462789764c622b5c603073e0e5c1808d250db60cfc97a833287bf170c2dc842287bb16c42e183dd0bae11721dcc5b10b86174c19cc5cf08b908d61cf83a9014e07fa100c0351135073e0be8177134904ce006800b1699029e0f2839718ba43d405381cf001e04cc19c820118ba150c2a08485001e0e5c1cf8335002231fc11a800d0e8e1efc1dc8c01011231b21dcc3b910d22ea21dcc0890f9230ca11ac3a502ee0e7c1d4839716ee2edc5e78bad175e08341868145136908060078011002a15ac63f8201001a08d45d68bbf07721efa19ccc5d0672003c1ef90ee8ad7315c63d8b97178600343e443df8cb2103c2d885c30b72005422e8731142a189c40341cf9206029c62e90f503ca16fc0bb8179073e16e41cb81cf07be103c01383390cae0d241978b43071a12bc14883db04f2482c073856a8673009c2df85b102ee0e7c2e1839706710f7e62e81e50b7e16c41cf83970a86150419a879b0cb60b8c17382910b9a1714073869b07be139a3cdcc5d0a82150c63f9103156249743d9879b184d2ac66048cb50d13497404441cf839e440c63f820118ae1f245cb42018402143c3a0873d247647946348235874a0e7c1d4839716ee21a45db42019562009a0e7cc5d02fa05dc0e784510126081488187470f7e074463f41cf98ba0ea41cb82351826009c17d910318fe33fc0e7820f18b5073e92e81ce814f0064481868918ba43d405380130b7e170c100802107e508060da81870b9a16fc1d2839f040227e2344c02118ba43d43445103800e003459150f58b7e16c40bb839f0b860e5c20185ff004e0ce619c83348d13170c2df890300260fcc1d2839721ea2a142ed81b513f217340c381a3003a1a2413882cea1eb17542e185bf00260fcc63049a593de269445bc8d300f222da4d2c17d02ee2692878c50f05f6009a877c5bf0b6205dc1cf85c3072e009c19c832ea1db195413c50e786f60cd2872c1b30516061a0a3c291028d33be32d837919dd3b061a185f081fb140407e4ebd90ce0f3a34ac2c10d2a0e9a35fc58b0719199e2ef86668ad70e345a184fb0b1e139a1f7c3ef0d7e14bc2b58b428df7139c2e24181833a0602357c3ef17b2129c22c45078d5e1bec2c8838c8a03140428384989d77068c2e381e28f773af476084351d751d6e186830920091c8627d856b01790a5e1be837707260e4414d82970c9e09f218ac3150f7514a61fb85570e421d6c294443f879210fa871c5c70be543860f981dca03f07b40dec1bd03090186030842895d3095c574501d897a122a804c35716cd129e25386209e670024381462585d218924ffc30713fe1eca3cbc20f0325197e17483610cbe4a0a1c7c583071e1e5c0ab4eff8c9e09ea115c5610b1602f20dbc221036e068a10fc22b043d3b0e2fe85db14ae18c273ece7d202a402c28f90089cfb4b4429285232141203640684bb21391a463488b4295332a6487a901f0a4a439a54cca990a46147c80e4a99953240a25a1c65b093515ee2bd8b429c73158c200854e9c0b180c0ef42b385160acc66c4dd78522060a31ec63d09b60b0c0a48011020304040744db38caa0b042ef86a699970b9c66582e29b6320046a0c83f15c5063e17187bb031d34962e786389a430474677c37f04f9339e0f8828d03110b760d882dc847b0cec11e4cd98cb609e266ac56d25f90b760f68184847b) (ReplayFast.packedGroup 6 0x270a0e6c5cf133d063e21b820d24ce259c3dc415b80ea009c0bb8179073e0e5c00b8493023e0cd432c85ff081e01e61dc85cc80eb005c0ad8493003a05dc1cf839700ea18f432d85430a820cd413e80790022039c0c7407980f2124c03a801d02b6150432d8543072e0e7c19a827d075208cc5c18c47180231b418680e703990fe692e8116839b05f40bb8a4913c601cc4744079892600740ad807502ee18f42a08543072e0e7c19a82e30a1e12c4473849f002201e40c7c543072e0e7c2a0833505c6239c37b849f0b6217941d48233031e196c2df8c2d052217120c7c65b0a860e5c1cf8541066a09f414e82e304fe1214287818f18662ea41868b770f1a029c5a4418f8a86150410688b30f561e9c8f2818f24ce07341fc8aef168d0fe60be830d1656025c46f86c511c107362a084851852045c5b94079988e3004636830d00f2029c5ab407984fe1e345da4075892600740bb817b00ea12c407482c3003e01e462b8c670972313a03cc17b02ee124c03a84b10022007c07482c3053a007403c80a707ba073464584b918e90f765d284b9171d07360bd81770962004400f80e905860a741ee8b4516e2073445943dd897222cc5ae8b35039b2bbc3d5418fa3ee1a5a03cc3a9072e08cc63d8b971676083445987a723ca063c0ea80a700f1063e0bb817910fe047203cc3a502fa05dc0bc839f07520e5c5cb8a9b152e083404b88a1020a22ba03ac493003a056c2df85b102ee05ec03a829d01d2312400884dd00f2063c5ab8b2f00062c846278079039a4a443cd8c5e831f124c0ad817b0b7e16c40bb8075053a312400880e909ba01e40e6865504fa0bec0c78b31166a0f741e8929124690f763fc91e524cd063e249801d02b605ec2df85b102ee01d414e8c49002203a426e83a9072e08cc03c81cd02fa170c1ee8c7516ba083404b818f07e6234a0c7c3a9072e08cc0c743dd892600740ad817b0b7e16c40bb8075053a312400880e909ba0ea41cb823300f207341ee818f079d0f76249829d02f616fc2d881771892195413e82fb02b6004403c83dd07f1063e1f1818e87f31fe48f2926716b10f763ff83a180061c6a0e6cb49163e2e3c00187dd07ca2c7a03ac493003a056c03a82c30caa007c008827d05f607345c18b87252247645cf41cd8b7e170c1f983a9072e08cc0c7c0790caa063c1ee84050b99063e1cf83a9039e43d42e8870103fe01da03cc1790b860e8420185d124e501d60538a1502f616fc2d8817718920ea41cb801d0466056c0be817900ea2e0c5ab8079080200440738b2f012e22a4468805711ed01e600e817d02ee00440738b2f031e025c3ce88fa80eb05ec2df85b102ee01d4624407782fa05dc0bc8079141a01dc513805112c901de039807713e901d61d4839709260074119815b02fa05dc0bc801f0022039c03a8b8716b22cc40c780970f3a22a446888fb00ae100447b407582fa01d45c78b49163e063c1fc88d1039a23a45768b8087f305ec1fc891d006200bc3b543f982f207340288b8115da26020c7c17d02f225a446b8051145101d60be817702f208344b489bb11ae28a403a805115b62d720adc4930b6205dc0bc85b902b6152c989854882b7005c24988d9003e056c2e185a507520e5c00e82331726170c008869716722d7c64888ca82b7007c46c8493003a143c1d2817d02ee0e7c2e183a9072e05ec0ad8c75256a005c2d28233170e10dc0c783f91a0a200425891e723aa03a41e6829d002206545988033006a22620c7c17d02f2104403c806f16b1056e00b801f0926236400e850f0b860ea41cb85a50466056c0c78c4f00221a5c5978b57000622120c7c01f0a1e05f40bc820d031e104c1fe841100f201bc5ae4413900220248ea925f1166499c181c29d05f60b9a0c7c50f086e0ffc4b3880082b71b7400f88d90926143c066816d171e2c445be818f1692056c5bb418f82fa05e4037841107fa202462c8b7682b7143c09480090e361cf43a088090f221d141fe83ff2472043c20c841308660bec181815b031e1f1413f871f244a13cc06248ed85f6047236ec49311b20ea41cb801d04662e6c0bb85c3003e169400e850f02fa05e42dc817b023a0bec36e80e900ce004414e88ed086e496c1068b2f16ae109446548ed989e1be651b92668dbb007c0bc85c30962220c62792670f7e47bc1fe8011082201e41d08b5c8927029c0508c7102ee05ec5ad800b003e324c0088b3307ca281c3d587dd096203a400b829d003a2e2c4598c4a814f1a5c053891887bf17ec92440a1814248a2166cbad18a508d60be81790df226344768051145d02861ef801124821b7400f817702f2170c0bd801d002e028407484b109260b342e79247002e1b7400f924100220f7c00e817b02ee028407484b109b6124c16683b90b9e171c0bc8263073e0ea41cb854308160ccc5629237046a1a62461c20d11850b362e185bf07e616c41d48397059a08ec22e923f21dd0b3613185cd0bf617f44d240a1803a0f7c36e801f0b8616fc00883f304c616c41d2839701ce0b3432985d10b8a14ac35980a10d3a185c31f43df80221b74920924d0a820f7c36e85b9248215142d88541003e170c2df83f315aa4b9c2588657002e49fc91b4ad5a482098c2df83a502ee170c2dc83a9072e05ec56a84af01d2007439882cd0c8e0282928c8d900dd))) (q (ReplayFast.packedGroup 6 0xc428785411672006c03a8b3480e70094593817700b605f400c8b2f0b620e942e1839705962ccc15180730a1e150459c801b166a01d4049842b08aa47fc0128b27096213041b28b4480eb00645978205045a065c5a092070f5501ce0128b2700322cbc59982a300b6009c17d826d0f9a479c8ea807300362cd2039c17d02ee065c102809308562b3c4db405b804a2c9c00c8b2f0c020e941cb817b1676016c01382fb06520cb41658b3316560a8c136879500e62ce400d8b3509761e1a039c26d0fa648f429087d5109a0344493405b8a1e2cec00c8b2f004a2c9c300801b166a016c17d8329187a2cca02dc025164e006c59a84bb00322cbc28781e3040a00c43a5819680630094593829d05520a8c5a292fb16650096249801d05b20094073801f07ca313a012c031004a039c0508075135e007c6124031803e039c03a817d02f205ec0188033006a224c02d8c3124ea101202dc3e501cd00c607383e500b60ea400e83a5004a00c40e4807502fa05e493a8b5d012e13ca02dc0a1075200741d280250062072403a817d02f249d4073827500e62efc5ae887b00020f743d5875f0eee106402d8195053a33641d891e080e70ea4050801d074a009401881c900ea26bc2d885b9002e01cc1d28025003a0ea40188107039109d61d4801d074a009401881c900ea05f40bc9275080a152c083c1070142196c0bb863d00ea039c1f185bf074a170c1d4815b0e8e08143d5819514720a7466c829103be2e2433c85c70c8e17ba083c0a100ea009c194817d02f20ea400e83a5004a072493a89af002e039c2d885c304ea115c212810707921c6c40c80df175210dc6744275804e028403a85bf0b6205dc0bd86031a4e4a34624827500f1152e00b80a1003a01d44d785b10b7201ce039854d0cb20ca48fd407395fa028432d8075135e16c42dc8a39032a064c14e820505ce0ca40ef86030a9d00c6073803100e60f94618407380ea05f40bc889f01ce49d41f284048063039c03a817d02ee05e40bd8031121224442a5927502b6005c0398b4902522dda2a5c15b002e301a212c5b10b722e5c2a58cd716c610dc04b8106839f300c01d40e7803e10940738b5d177e02840738075135e303409481cf09e7005c5c741cf839e00942df817d02f2170c04b83f311491096073801f00ea05f40bc92751861106600e8c4f0b7e16c40bb817b1892100614e8af287bb01d405089af181a05dc0bd82c30c7a1954074827d197a12c4194926f19a5073e0738011003e2cd2073c07502fa05e400880e7039e2cb493a842481cf05dc0bd80e7053a03a425883cf0ffe1c6c16cc075059b000c002817d02f22d3493a8bb2839f05dc0bd80e7053a100407440e7803a039c5da80a107ba00740738c57092601d400280170e361f743ff87f309620f34473842b059a127c20c40e789260f740508075135e16c40bb85b902f6039c25880e9002e073c5cb838d16ee001438191d5032e065410281a525062e042a7818704de0c020e7c493014200741ee80e7096213cc3ff83cd086e10ac3f98017004a0f1c03a85bf0b860ea41cb83f3039e081411d81970bfa475454a8bc305b215ae24f88e685b3440c5e082d9078913ce05085bf24aa20d40ca81a51786196c5d98a770b89039e2498025078e16fc2e183cf0ffe49540cb80e709e60fcc0be817711e601cc4f844f3802e20d45bb40e7879e1ffc3b580e7092600a438d449380222cf2212cb1b00122c8a20ccc9f08220f12209c5fd24910f7620983c70142007403a89af0b7e16c40be817702f6121426f8c49053a005c00883dd18022cac5be8425184612e453487ff24aa065c3ce8ade87bb05ec0bb80a10b7e0f1c2d88413090a005c624829d003a01d44d78493083212e41ee8c6709e61c0c56f91d5085610dc21d819719ca345c102856b251913ce0be817900062dc493a8c428833124c0bd8177014216fc2d88413090a312414e801d00ea0f3c3fd87ff2476217492a84190cb2180419492830f9608140cb8c66892705ec0bb80a10b7e16c420984850022312414e801d00ea2cbc5a284b914d21fec3ff923b24aa037c0cb9293168d104e0508075135e05dc0bd867505861954074801104fa12c419484130ff648ec2498b2b2222037c5a3449382ee028431e807508261ffc1d2817d02f20e7c1d4839709261c6c0018a9b24ea30da249c177014205ec16180e9096201d432a827d0652104c3fd923b23ce1ffc20c8703084b01d405089af02fa05e40018b5324ea2ffa20cc17d02f2037c38d800316e649d46224413814205dc161817b160603a2200c4b10fb9063e657819682b72bf40c940a18142328a083c17d02ee05e445388bb020e23f2079c29d05f61be203ac01d01e6056c46c8075004e0bec00f869716ba2d5c5af8b59031e005c5a440f3802e013c079815b0b8616e41d48397084a00741198011170230d420b817d18562cb4616820d012e2352079c01d0022056c46c8075004e16fc2d8817702f20e7c2e185b907520e5c08f832f120603cc1e383f3002e1a5c1198457084a104c87a81cd00ee1002209c235039e2d22079c0f302b623640c440f3873e01d40138397065e056c48186590b7e16c42e185b907520a4400f84af002e115c65c8b8f181a126c11980f30a4232f2202cbbf02522d72200cb83170e2c7c5bb8b9f000a) (q (ReplayFast.packedGroup 6 0x48400585fb089233e4198871b0ffe330421582cd05ca16fc2e1801307e608d41f280790caa2d1227bc2cd0bf6313c38d87ff05ca4a3c63343b9866204dc1dc8d03174513ce1f2823489270cc42d885c308ba124c108820f00422e0a249cb9f041a008462f43318242002c04785bf02fa05dc2e1801b03f60814049842b08a2006400783f30662083c5a08cc5084b0f9456f4331989e2cbc1f28235079a079450741fb80162052099c39f072e009c91883348243023c0d0812102662d240fd881502fa05dc102809308a200645b6820f16ad07ee00d8b5d039605f40bb890316be48c42878815040a024c215800f07fe43d492c4133834205f40bc8132834305f40bc800d00d22d32090c71b011e04dc0be81790ffe043c090813399f201ba090c2cd0e8e1efc0ea821116da17ec205842b08922d7409082e517b504863a387bf03aa08445b685fb24ce4ab45ab410f8396029e0be817911b201bc5b4408f8b6216e417d802702ee05e409b8331023a153c01283a9072e029c64f8301021e332c97a808e821f0c04173865b03424a72053c2fb02f204dc19882e302fa0ea405382fb026e0cc4173817702f2047408781fb05820b8c09981210042009432d85bf0b62139c2e2829117fd048617d833105ce0b0401382e304fe143c1668121061a2f3c5b9812907ba00645d44121859a0e941cf83a9072e2eec5ac81290242006c5c383dd828a2a82090c0250b7e16c427388e7093e04820fdcc4718020c34636410f85f60cc40fd8133021d07ee171817d02f20ea4053c06f014e07ea087c2cd05f6009c0bb81790662047400087770e7a1e442d885b90a9e0b9c14e82e304fe143c1ee8c27179e2dcc094810f018a05140768ba9001e2d1a1eec7470f561cf43c883dd084a006c628842b001e065c249830d18ea305456f4493980a083c60e4425884a0c345be8c8d183910965c38c8d19050f7617d80270a1e0b341d2839f07520e5c2fd840b08a20f741868bbb16b22e1c0948145021d0f7660288b316f90cc601385b102ee05e42dc811d0a9904de0bb8179026e23b409b83dd0662041c66d4331866204dc918850f084a124c8e78bbc8927226c1668c4d13ba180c1d2839f07520e5c8e78bb71796177c0aa8bc8884b0cc409b889b2462040c13a82cd1936180c614800b0f3e315c3a387d3154a33dc2ef815519e50f761ee891916d10f7609b800b082e48440bb81790a1e047a1dfc42b17cd0cee37f8aa28497092c39e4137872e0e7c19983310b6216e4013854f0602081464f842b059a05f40bd813718120cec00589a31716006400d8c4b19262b7c0ad83e307ca06940268b32867705f40bc806916b504de1cb839f06660cc42d885b9004e153c1808205193e10ac301850f09ee0b3401283a5077e193419d813709260b2c13a8b53084a2d5c18583dd05460f0454144938c9a16c42e18019044e4af422e4137840a16c42e183a9072e002c1ee929d0c5604dc22e43dd859a00644ae8c5a86770b3464f842b184e09d45b9800b13460cea1dfc397073e0ccc19885b10b72009c2a78c9f077e0f72212c2cd16a61e3c5a443dd84ea2dba1dfc2cd072e0e7c19985b10b72009c2a78301040a10ac0058c211a46268c1858ba30f3e0064631433b975200644ae8c6c866316fc1d2839f0b720e5c19883bf07ba0a642578901084a321c0bc817b067630845e4812912fe242c060896c884b0efc48c8b6e87bb32ac1dfd13b073e0e5c198817702f204741cf8397066205f40bc83dd084a0efc0348b58877f0cec1df827516a50efe0be8179077e01a45b943bf859a009c287817d02f20efc0f2806f09261f4c43b8aa504d61b3c5b8827f0dd6307a249c50f059a1e245a588ff1636003c5a443bf859a009c287817b0112091c3df87890226033c06a8747125624bc1df84911259109613a8b5a87bb0e7c1cb8331004e143c1ee8cb518e23024005830d24c62ef21eec0270a1e0b341d2839f07520e5c1ee8c8f180a002c18589170f3e2e1c00c92b487bb0f7460c44198e8e21da1eec33b004e143c005926317890ec618387e886770c1c1848c26861f089c5c4427584ea246216cc42b10710b360128bea820f05dc0bc810684eb1b6c34b40a782fa05e493a80a6820f150c08f41058ca21a8a050c02907520e5c94187d7130901ce2e989848063174c95f402d8bba4afa014c00f00362e9c0188029003200942df85b109ce01cc3d587d310be02840828107005a312c1538c66820f00641d28397004a0b4c0734105814200641d28397004a0b4c30086c1020a4a0c03a820518ba065c4228bb4820b05dc00c83a5072e00941698071039605e408382fb03c6325c10281971896319c62f84c10d0a09a44e789750e0a0cec082830e820f0e941cb802505a6041c1368cb0820f05f40bd84c1154a238c4928c4b005e0652050c0190c0200945fb8bd70142065c102928303c633b45ef40a1804a00641d2839705a6039c050407380e600c2073c659065209f2050c02517ee2f5c1528bde80eb0ca41734073859a1d1a02dc02517a613046114029806200a402d87aa805300945f18019189e01cc64982a3074a0e5c1658601174e333403a81950fa600a43a34075a4862312039c02517c600646279283040a016c3d588c5174e333202dc821177d00c600c8b2f00b601cc1949283004e) (ReplayFast.packedGroup 6 0xe8c14c45a5828a4a5a1eec00902520f7208dc63d09b605e408d838c8b3316342c9838c81bb065c93880dc870f16641c385838c0217f431f457b864e09f22aec7cd102220c22a5c4391b620ffa27cc6510bf221b227bc3e510c513ce287849689df16ec2d6801b002e1382257d245032500960128cc6843f009410f4493804a1c8222bc0250af51016012861e877300945bd43a9804a197a115c02504550e960128624866f009419b439f804a1ab21cbc02523e90dbe0128988869300944be432f804a1572166c02509f107e601281f8850b00945ea4275804a31ca0fdc025148d075e01281d6834300945bf417d804a285a01fc025007d05ee0128284827b009409e40bd804a02f2023c025008d05e616192fa8177018c05d4177886e2b7a09bc4b910b504ce6ad80151ddd04862879210821f177434e41078e8e1f4c55240cf89ae2a9a053c43707f5028632b8494811f081440a4077886a2b5a02dc51f07f9014e21c83fa804b00942e185b904ea10a2027c0ed132e1d1406240298546168a013c1a523e10096012800b03410096166839f075201dc0278029004a009c0a281ff00a5009e02d802712823062012c05b004e250416683a5073e0ea41cb802516fa006c5f481fb06d6303421587bd152d009602d80270bfe0dac205842b004a2e5c00d8cbd0e361ffc1e683e5011d0096013805b0bfe102c16680290256009400d8449170e2e2c5cf865900de4af45c1406f92b6083c38182fb167d009601382cd0256016c2ff840d06d601dc01480250b7e16c4270806f097a12ec6668c75171e324c5f48cc50e06475403c8c4f0e66083c08380d5032d01e63288db305821f62037c02700b617fc8eb840c8053016c0138941059a16c42e1834b193e00a42878541085601bc5cb8b7d02562e2c32c832901424a0c13e845d171e0814113829d09762b6c5c1406f859a01bc38d8819072e0e7c1d283a9152e31a45d7407780b6009c13a83a5073e0ea41cb871b10321cd42878541153631a45a6406f922e268c17d84ee804f05f40bc8079004e01dc5a9806f080a236203bc05b00ee009c053407782ee05e41a4889a80a309fc41d4027877201e402d82cd004e00a446c807700a203b402980d1019e30640bb817906924c4c04789551945023e0078b3a80a7041c029405182f205ec028890c80ef00a40bb8179175e2f045dc811f023a143c17d8120804f2e6c0478cdb11b21c6c4048c7f07f60ff4215850f00ee009c102810d85f62052047c2cd00b601e43a387d30e362024300808f1842043401382fb06523024552852b184504364398c10811f05dc0bc832d023901460be817b1236014444b407980b60b3401283a502ee05e41cb817b00f21cf43c8808f0052043420b810f16ee04a44a4890d1746034406792c1132625cc2f0836e821f105c166817702f205144a48129178904361668bc1172604a40a2810d21e20f72083c17d02ee05e4083894900a222e2083c17d02ee05e402b80551139023e03c808f11b2336c8e4880902060e7c1cb8b190a1e009c1978c3905220622047c0790b7e16e42578ce323922024081839f072e2c642878521004e0cbc5a18cf280f3043c0998c3902fa05e493a8b6880b705f40bc808f00f2016c083813702661014166817d02ee2dcc5af85250926245c5a4871b10122b5c2158093045a006c5b6843516b904de02d8457026e124e0068b4c826f115c09b807900b6041c1668c7f193e10ac1a5850f011e245c5a4801b16ba2c942608d2716e1115e03c8c7f02fa05e4202410780f204dc0838c18880b49d461c413382fa05e49288b5880b704cc60c805b0772101400592110a4a3442202c05b19b50ee620b8cda86df1a6c16943318a4a484216cc525122d04ce09b8079020d016e03c813700b6041e4d78c7e80b7016c5f4805b00f2041c02d81fb085604ca0fdcc9f18a104ce005873d0f2247243ff805b026e04cc0278079011e07ea099c34b026507ee00782cd0036143c088840505ca0f3460a83e51a4e2d12083c00b180a327c215810682db17443534107803630340078c2515bd016e0058079026e16c42dc839703f630145be834b0c06327c2a6865b00b6112431f8c1d02da300464682cd053a0aa461185dd1515016e0fd85b10b7201e4602834b0a9a121408385c3193e117409b842b0c06002c32d85bf164a12c402d85c50bae340a0fdc00b00f2023c166839f072e07ec19a8b87004e08d6287891683f70b34005808f0696143c48b83b882db196c95e412182fa05dc38d8815101208141ff842b012503be28f8d1a80a705f40bb8179136224f402988ac80f3072c047812100f223640fd80ef172616fc2e1801b001e32e41f984f3167103be0e5890311b2002c20b8aad01de0b6411a40ef882e040c005817d02ee10ac07792310126143c10291f3163103be40a8b11059a05f40bb816d02f6079c0f48b770662014444b80ef11710cc6166817702da05e40bd8949121a03be1b7858302b203bc460423582fa05e447a8a3100a226420fdc07903962364090800b011e16c42e1807103f6081410680770856115c11a8417107108d60108c5280f3023c09081fb040a0cc4090800b011e01e411a8b9a8773498c5bb423599f201da03cc121001604dc21584930bf611241dc820d00f213da083ccbd020e303203cc137011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231453d868492db0aa452843898bb216ec23d84790712138c1f04969866e0f824b3c0071b3925966db8d4d041a36aa2b4c569085121361be8375072a0e4410181dc872f06c40d983970d2b0a5402346318636011a10ec185030e079413f884c83c30a943d140dd828a083406e403f843a08a401f869703c10fc612d8630825f141447340798d2a12446d9807921ce4bd409743ef896229d2115c653093212742e8852b0afe04b435984a50c2e08ac1f885ee86b3196413e86e70dc617e45f6431587de0d6418a487da4ce21f4459495596860b8c8048122929b10ec5858af892970a944d047d7828a1f5a4a4c4b90f0d169610a85a5117d24f6287926483eb003479440b783ea1892031c063016d24de1ae8cc290633b341848ed885d70bac1788cd888d713f427041b98b8e06e435c85f10b9620c423589f88f4b02a45f48451192e08b43d28b890176024a499c20d02b51db621c821124b5143618a876d055e011a1a3c347023a04942b3850c925f0f8c21583e0925b12e4429492b88762b7a493c44f0179125625284cb0929249668190ae8abb223c42f87b70efe036e2ae80da923b0c3446840d9828a03b44cb877d01b1246e15182a720dd2466108894c922300243a047c3853a1f0a31fcb990c7d097e2fa825f0bdd24368f485ee921714b405e412d8d6615fc3518381025924263228aae8b73140c11544eb8b7213ac723830b1c99240e2c789b284a7093c12986c68b031acc2e8809f0bea0dc623f83f284330dc410c434186821602080c10119b11f1648187c481171514045407d800601f2406c0cd1019240e066896e89bf16b426f46cf8cb21b3a480c31d1a411e262ea8c608aff19243c4436d86da15fa10dc21b1d8516262c48e38836f17540db46ad8a061ab2241c5fd0905068e35986490cda0d644f2419f8ba2067c0d145918d46164434f48fd8a06194c26b83eb0f1208ac24e48fb841a10dc55581928203004400b88e702d2040247bc6bd008d16de07f82530b6e08ea47ac58f0b2218e2479c20f1ded17ae2f58ef691e30c1c40a477588ea18e226fc5bb0eea0b2426f48ed841e3a8a2bbc3e50fb910f62bb843c91d31adc97048e388a21f923c1c4a109ed155e23985f288c715f4231443d887a155c3c148e1841e3fe23e2cf87054a3e3a11ec7c50479118e27683c908c6207e40f871e91bf16444bd446588ca19022aac377007d128e2aa84a291b3158c2c380bc91af177426b83e091ab0b0c0bc84db025e05b632d816c91a7161c27385b30a9d19f61938af70cfa07823f1c5211909084e16382b7008d05d62a28ae10fc60cac98f866b04261b8c1c085f902ea141a3b5c5dd0c06305a220c447088202f4282876a91a32be41088d410f71232e329849c9183148c63e87689177180c4bc48b987ca10d456f43238646011a457c32704ed013e002804e915b0b3c02388a984b6027a453c543160e10242e584470882126c24e837909f615b405e48a5854a0652450c4c1055206b2284c50907e5022e1968a71024a022c1c18a2284033c4c2508fec805f00bc10088f0805f00cc0178932913f0e8c0c147758b5a16ec27046d58daa1dd2203c5ff080d227629b85ad0b522ad244dc5370b5a16a41c6858f15692266351869f06f629f244bca330249114e221840a8123165c04885e2888b114c22248938ba6340a43fc4b9091521ce58b81fe84ab17e41c4863904aa241a079c27901e609ea3a1c1450e8516861e083c30b4121b614e8c12909b0c2450048318bbe06cc15b81a28fb3001c0068d688faf0aa406e47d5808e07e40df81848f97003400580071a551ef600680071acd1e8621d89468f3b0a2c01f407d812e01f438147798cb21de23c7c65312950e961a683a48ea7142433c43d38d6619242e888a307a61d4a3c6c50524091e262e889ac8903175c240477986521cce13d873304f91a9617286a515491dae329849b093214b426580bc8b27164c2cb8c7886a3049408f835116f11d7e46d874b88761f0239ac439082e0fea399c2e90602287c5ca803e84e309bc1388a208e5b0aec18d82768e470adc16381f88e432d5410f8b8886f3047c1bc81228bcb18cc2f280828e17038c0924705865a325a380c5471709198e1d786628dd7000c3a046dd871a115c5a146db85ca13043fd885d111d19f613d8c6f007d0f561ea87408aff15fc33e45c3802205aa240c70d0bf218c205cc5ff0b8501062408041017110fe231843e84331c2c3d082188d9f0c7c374838104f9116e2c4845a86670ccc022837703bd17961c285e489d738b42758e368d8b0a9441d454989fa02f2286c58b0a91142e005846e869f0d3c023832303fd05661b3815885f30be428692a886f30de40b540438086142a356c56908f202f205dc47d017519f633e8706887f15f421f40f78d1613fc2c880f68b031cb41b486090d8a1604533469b8ca6134c24e4697869a0ddc02340f58c061f945388547065a03d217bc5c705ed197e21a8ab88c5712e449b4625873a0e440f081dd0bfa08ea2c2c7791549055e18583071b8504d617f8585060e0c240ab81350e0d187e183830920b9111622280bc8bc332ec85745c38a66103221ec46107ee10f22dfc41722a116e62758e5b060e38da275c30d061238ba251c575090e13ac25187228a5315dc23085288b63105c89143a3873a) (ReplayFast.packedGroup 6 0x26963a381e0885317fc64a85c90ba2103421486e70dbe16a41bd8ca693430a946464997845a2e224c9c21515c5250e1d9886e8fcf250c571829d10920b9c92f87e685eb19e450882f504f1264625888ca931b004c3ec49898c9a04e24bac2a7107509c65a587d280eb180418a855f04e201d22d5c2a715a1153e3298974892b194c2d985ab0a9e125236ac653092a1ad436a4985916a1f424c0c655113209f24bfd317260d25f617d8b3692f70f0c0bb486f8e3621ba161c179058622624bac4d7025a02fa1b2c4db06c90ea61d480e6907f0a743774613907e184a104c435041125ce5a188e70a1e12c490043998dfe0e624a1c20f032e10d4493cb150f4d22d628788b491ff09fc2cd43a98cb20ca41d4827a916b12c41c648a7897a0f5231ec27f0c7a2f92433c9fd0ff50f561ea80a48daf0a94504463d893e27922ccc4c102a6219c5fd422b845614ac36b857e86cb0e3447388d5058618f41b2859880f30b0403c82e691470a9c65b4841802606d42c0480f8baa06d42f8926d13f11f5e872855598261554578477f8cb61b642e646efa3ce47541e78c3b03291b663de82e70d3e0dec36c858321cd1ac630e8aea8b0f33640fd82e28adf474c21a884089db12cc294440d881a32542b7449189221bba262c4ed098915262c385488d5734ec20b8dda8d432ff4092468b81da3cea2bec2a30d0d13162be83c9087e1aac2624687a48a065233dc6530936115c46546338c6619cc589902e8ce70c2418390548c67443c8b4830d20711796952930681f7140407d45998b322baa2e0c5dd0ca61a742dc88ca86bb0d740ff8bd906950d4e1ce823a84830d4c1204535861609aa221c443124d06862a18b070812477c0d044fd8a0613f447345339286048a282c0bd09fe141497341678126005c677816689c7196c39942eb85d6442445a902c85d7138c175830d2299138e81b830920910e8e1d184cf86aa07fa23dc49d092e193430e44418bba194c22088a28893085490e42eb86160c1c890417d8cb605f439941a18896229a0bec2eb06220c6c0be81a087ab217c3bf8bfa8773180434388df0dbd0e66107868483fb07f466189aa81bb0aa406e43898ba64bca08bc30d022e4ac447f43378f2a2a92119c4bb110505be92a925f10f904ce2a183b8810714d42074043803e020c021801508924a3401083d5026614cc0b7800b000e08cc1a48d3313ba34c20b7c3d50086112494681330bb225cc64f413387aa020c2248043251a327c2b18015004216b429f8429069204cc119908b025605bc8004233800e364c4ee8d96826717640218449251a327c2b185fb0b5a10a41a48d03216d020e2248043251a327c2ec8083026612c41f083370cf504ce02180150106037c224928d0a1e4c641ea40df8016001c6964083808600542ec84490bf6037c1cf8ae7251a14fc2998389193e2e34241802107aa121404183e307c213fc26783490ce5020e021801508921f64946850f193e104404183d481bf0e242fd80430892327c946850f082200541ea84850bb21ac41f0834907c6205c041c08309423c3a041c48d101e0f12021c0431f7a008402190cb07aa010c4ee80830bca44d2041d10f0087010c1ea85d9089217ec942853f0816143c00a87d912d1010e22485fb08f64a14287801500420e640e583d5090a0e242ec801b078e17b4358854d07c2162c31c80830d421914102890704660e4c1bb804301be3fd409980071a364712099c1331b2237d42718db481bf170431980070d1612f406f848f1b06351458488108d17363c6ac830d028a2aea319c8151a360c3482945c18fb220541868f8889c712f43eb447b889211ec94243378a7e0cda23dc01508f619ec1ea84b10a1e1f2c98c447b83960f5424284490bb217ec00d853f0a6a0084205833708520f842dd847b09c618cc04187170d1608cc12885c092e7143c4b4c9692631037e29180de8cf70f542428389089217642fd83e10cf64a1420585630851204e214840a81bf0c3406f874d10261bf48f28cfb0c7125be1868a1887ab11241ea92849217002c0068e108f7b09f41a682788bcb17ec2ec8d0287ab006c1c485e50042007c1ea87bd11d33fa48da8ef321e6456c28a912c8d4311242fd840b0ac600841c485d900361ac42a683e10b1618e404186450bce241c35047bd8bb217ec2f28d0323610f5622485fb0816158c1ea85330b5a1ef41a484288a6711242fd840b0ac6007c2f283890036153457b85e30a651ef62f290aa87ab11242fd840b0ac617941ea85ad08520d2485543d5804217941ea90f28ce717342fa865d03920bc433943d587aa007c2f28fe887ab11242fd840b0712158c2f2854d07aa00542f287bd0e8d0f5622485fb0816007c2f2801b0fa6456c151826d05f6287c18085e307a9236629b890a8bcb11242fd840b089217642f283e1250a14dc19b45e5871211242ec85fb09ae1344264928511b211ec2f2451586121452299cc81064e0f5612c811c871311242fd801b0fca008400f8015065e27ec205853d0a660e2405e896f1fd23dc46f1800511d2413477991b31ee243cc0a282a901da0f524b7c44913f6143c8e780150fb225bc22489fb0a6614f400f832f0bf6102c1c480bd0a1e346c4748f7892df007c787844913f6143c8e74969896225a2474c5d90e1a133c47446858552)) (q (ReplayFast.packedGroup 6 0x84420433d867a0d72129c39d04a5124e2d484928dab129436a49038b9e4412286d2c50a1901862b8806089231584248436582360d9245cc6030db9159e23989028233159c08c42558bae095224bc00711710efe26b88cb0a1e14ec24b83bf11ad125e1f583ed092d265618582d89087176494d435585360d54312467d8af619f41be8af68acb10e4421830311a1124e2b284931685210e052884319fd14c60109068892f02f429884970ada0de2253c531094d262e18682d88efb16a409d853106f1036e3fd91e70efa036a41ec4bd0546254c41e80c111b924de076803691c72d845b292e891bf0cb480648a98ca24a0404f488b9eae12848af482f905e4572443c4271add21ae21a820f15b50d8621a836124d647bc8e98859855a0ffa373c6df11be1b9a417c4a11ea9071e0e388a8905312ec546470b95fa4882045c32d0a8a022c5534359865a29c44ed815081171c2c0454175954e15140ba832b062a0d623b3c5d10ecd203614e8c8c80633f640188fbe8eeb111446b445b89ae02fc3c784990b76116c57344818bf21c342eb877509011f7e92a87950a39169621c85a48f5f1304154888a8f03174c4fb476f828a20ba3b3c6b30afe1d9c34f474f95f64a843a74701a406113a378c20d17ce038408588148ca31744605435f89620d7a316c69f096220fa309c5211109165e21d82150c251476152851d0e7d112e0068f2287b3163c1ec845c80670cbc019442988762c920f7cba108b900ce01990aa821b003c3d240dd8ba6258a019c03301ba1e0400b81ef2115037608680dd03df27747cf410d806600443f2842b0a8e04347578d9f000e1bc206ec03301ba422a086c10d0066062c0f7907a844b482c6f441ef928210842a387e50bfe08941968a710fbe07bc5c8862d047501964a0870100ca0542194d02d008640c20fed037008640ea086c86b021a07f401987e508562c9425d8249802e3e7a0fec86b03fa181c08680330fca10ac59284b9049107f6086803303fa25043f284710856151c1e3845d0b2e049437882fb12b63ac20fec7e5085603d442c8b250f66485a019c0332019043619481fd0ca21f9447185470f02112c71d90852132002c4ee820f1f320434587432983fa19443f28547128210ac214886b06523aca378c20d102a1dbc0704651806617fc8038389202107f60fe86510fca03d422590748ca300cc0fe801b200d07f6019818b03fa1bc407a8ea520e621644f88c8d054a194484046f1831600cc0fe8e292006401400589a52026194632886f083fb07f406e90028f4b005c3d247818a8e1f94195898a885317fc21492f28dc7109c82146e1887629ac2274595854612ec56d40dd8a8e1f942ff80dc81eb151c1968a7102a224dc07a83850dc5037606e85948c530aa464645958cb20cac31485950dd118a698f832b104e0492194c0e102860d42070c20d132903762a3931f065603840924033890a00cc06e81af801e289206ec48500660374194801b035e39847cf4329890a005c01941af82563e62019c9b301ba17fc01987af065206bc370920b0c5106be01987af0bfe06bc3c047af8256001c74980111a8d1e062ff83290f6618a67d28007002236920d7c2a512920db43c08ea51052001c40640338bfe18a40d785ff0c521b0438d878704921d1c3d58c8d053e00ca1b6c57303c109262ff920b217a1cc486041afa4163ad2019c73d252a1c6c4248a430876085456f807f006609240d787af110e0db430a49b381ba04ac4f080071366366400f8d7293c303744f089fd0e8e1efc4fa927713e128360218a09803e3e824fecea900863ac24fac9a50de219444fa8043217927d684e8427213127c683a804320f9278606e89e113c70c1c4ad49e181ba04ac4d8812b134a1bc4328909d13ab007c7d249b3802a00447cc49b1a0ea25f600f8f948de317fc09c89d481bb03748454573a47a49ac25c857281bb03744be86590ef2003c83c89670de125f64be80dd001e26c451286590bfe1c6c3a3894906c2073490591bc93631de42ff8d9513620f9425c885309423c7a4bec0dd12fa006c842497d81ba19642ff801b001e1de46cc9075000e1d1c3d589b3041e25f440a49d5a41642724ddc65900dd20367ca80111b29037606e8ea70cb21de475281cd1d621ed61b087470a7b003474340dd8a7a422c06e87b5001a3c9a3dac6590ef241e4378c06f039a42b206ec7b51376001c37880dd002236843988de681bb17fc37883c7039a482c7d090bd101a0372378c9bb000e17fc32c843b085e0d8493586f1139e00449058da4939f482c7d247b58bfe1de44e780071b2a00447ca81450f6a26c24e7c5ff0e3625244d8d20b210114f62ff853d1d4e196409c8ea88a7b26c484285ff0a7926c64d889bb001a19642ff81391e4526ee3a38659089d26ce32c81cd027242624d8c6590bfe1de409c907490fb4244295908e900f1d1c227453d8712423a227c7ab0f7e21f205cc5ff0172102c207853d059902e62278443059a02e2217c20d06c210ec2178afa8f6b25243c08a6c8dc325243ca89d48c531c6c4a440e9828603a21b0c7bf0f56083c4be91cc80b303ac02c809500990ca625d81450f6907f62ff8659100e0ca41b0928303fa24dc31486e08b6f16dc0ef49af8bba27824d6c9a5231907f619483612506093c11d839103f9) (q (ReplayFast.packedGroup 6 0x344807896d028a12c43a38741071a1eac3a4850f118a4834089820513a227c226cca270a6200cc02190bf04f618a451b427b944e178c17a827b0882001c88f42f58cb605a467785930a8613640b5427b8bc6289c0218531006619d422f880d04f6034400f89f684f7010c85a40d1855203340c5865b042a1bfc91586850f4e12c443a838d11ce143c36882fb04f6138c54880ff124603444e242d3991a44f213cc4410ba6007c021865b0a8606840108b43071a132426883790d5a0b3412f900912aa0bd435e8279063a0b4a220c0dd0ba6135c05f88e707d714b422088d715ce0faa22fcd0f0d7e117a36ec5430db928a610683f8941b010c504c01f1fcd178e2f18043144d27f600380151b3526c610883f88f87193485b45e38bc6422a1f5c3eb11b1178e0108a271452178c85f906b141a0f1c4fe851513e21dac00a90bd141226922f1ceaf0f8641a410a85e31362291c2a18133017e007c7d2894b14663e52523c01f1f0926c618591db054a007c1e38fa50ed600544d8881712ad178e10a8031019a145415191fd23b60bec1858a470a8604cc5b581250b9a111c2f1864d03c641fa523c989202128e618581068f8741c43e18a37803e3e9a3e1c8bf0f562d2c3e147538ea617c2519d29d0c9a3e8a518c30713e528be18489f294530374513c0312145288e0068f249433051429287628d630e3435888e6942f003478b4a15801a3cea508c00d1e6d00c600a87d90061283e0038d829413001c6d049cd9aaa35246a289611a95272e4e683b5139527de0068f0693eb003479649e1841a1d924c7c2a5131d246621c8918938f36144c7c98f1561091e123898f83ca168a4c1c20d06121d924bec0071b2d25460038d4c924f351c0028e86920f001c6e54903800e36aa463c0071bd5203600387c3802a369a3c0c00d1e5d1dd601080151475039e15285a28063007c01880e71d2d0efe77c81db8cb6093414882e306ea1dd2073c0e703b600941df46f18f561efc4e344458bba11122dcc1f30b450efe0188ef883b70efc07387a91db200c60ed80310bba135c32b83bf0f860fd407381db0062043c2dc898f003e3fba2dcc03109ae17740ed8657077e1f0c37881db131e458c1df87470f56076c4c785b88de3076c5d380308b730a8c4599132806300c40ed87810de20efc32b801f075216e40378fbc8f030efc0ed80310de2195c1d48781226e01bc2dc47818c5216e63a3844f226500c601885b9003e3fca2dcc0310de20efc3a387ab237a22fc3c040318de2076c1df85b9003e195c1e387470f563f2c6329221006116e637880e7077e0aa436b85b88de3263c0edc0e707ea076c08781db01ce0094378477585a60e6c3578a2c8de30efc378801f1fe246ec31491c08de3076c073802503b60efc32d8747089e196c421913483b70efc0c581db124e1bc20edc01f03b63f2c3ba81db077e3fd47f785c11fe51dd648381db0eea007c7e5477583b60efc378864d003e210c3a387ab1fe648847de46f183b6007c7f841db8de20efc0c581db124e45920edc3bf03b61bc43ba85b9077d1e062dc87758552459a378c3bf0f52039a2f3c7c910ca24ca2b0c18715d206220edc5d903b60efc066818b0889076e1df81db0ac2459c3a387ab241a443a2b0c1db0bb217f4143916483b70efc3a387ab01ce076c2b091370a2a47122b0c97514fe260a0edc5fd03b5039e1df856101ce1bc475385e71d62195c03787811d491bc607388c7077e179c0738eb116023a943c0856081cf179c4818a0912061dd42b08175077e403421c86f112fa20340734903877e15843ba8175201a051439e929512a21d1c2f38657089e1e0483e4775877e179c2b086570eea177426b801f12063e843e1c71b0872085464688490f85240e067900d028a1cf494a8951120642324a8c43912a11dd63ba88fd803e3e7a3bac3bf0bce1dd4426d0910d8642f23bac2a91099179e4c785618bce278405f84d711ce196c85b856109ae04b447e84a50ee9278675783bf0bce278485c801f216a18a47cf49e18cb6210c403907a924f177400f84450a9d179e2f390b70a9e179c483c3bf0316177400f84448bcf422c75785e7077e007c7cf89038546213664690b48bcf42dc1df801f131217f42f3884d1f4e252c7ca484d877e2574106907a8bcf3e9486285152101170621c8215124e31922dccc8d22c5111632985cd09ae005405f84990ac216e496b84450c321adc2f745b9817e194c26b84992532235c1f585b90b821a9c2f38199120e18d20edc79f03b625723c7c32706b6339c5fe472597da1ba22b2c5fd0cf9156e32d83270af62134665454b854e2942279c49f09e50efe01083be88b7159410884b10ab6152a087c65309e2135c2e980250f1e116c35b83ed1206043a1dfc3bf0a62434c01290f8877f00841df89ed13c21c6c39e8809252a3afc87b8211127e10e4029873500fe079420887251c8527862e989f721950efe1df801f1f59276e2e58978877f0efc29890fd13670c243f7c7470fdd265620b8998877f43f475f83bf132a40821dfcebf0e8e217c86580cd077e43ec15390f90c9a26242fe90f7190a0ab4052498f8ba60b52407c013101d11060218440825b1744096443d88c210f212ac70d04a925ee324898e8a9f17442a74841876e25ea161c655058508ae11588ca86bb) (ReplayFast.packedGroup 6 0x37476d8eb9021e3b8400a89511336053476440dd813200c40218ef70132008406e8e97002a026401880430296053630189891df1052e08189cd02963b144558ed082970c2c1388aa481bb026401080310296037400a8ec71ab6258400387fd1da5052e0878e98817f1bfc2c24099803e026401880bf0c06035c4c4905081af00c430181130a8606845b58c9512f2111c4758378813300c405f876b003e02fc08980310086043c0818021029607cc04c80d71f963fcc1858043029a38947d78157801626920a6c4491f59035e06b91670086458c869862901e3002c72940d780860c2c07890fb05461eb4502879e8133008416880bf021e00c402180d722de3fec04c91c68297180c7028a1f06ee0d4c19940f18c0628e4003800b12f2005469d40d780420b4405f810f01ae3f4c8b990d90c5200347ad40d7821e035c8838fff054632340068f8281af043c0188603022602647d989a5054a253c0058e268133043c018860302260a9c04c80f11349026615381450206043c01886030086044c635814b040a05344d1810712ea1cf4381842b05f64a54969928d193e287c5f0807b01ae14dc2f68a8903da0cf472282df0c7e275c4e98099068227620a6c10f1429052e702830103e60bec722800b020d03c64a78850817f02fc078801f05da3e22078c0310086008407f80bf021e12141e38103008a055c33a85dd09ae194c00f816301e23eac7da8fcd1fa627ac2ce830d149226d437c87b9029a052c8ea84c71486209416b8a1d055503c62ee8653003e040c26b81630cea00c402180ff090a0f1c0b283071f5a083410b88f1149226d414e829f001a001c0a686a3098e20943c580f1123e005417c41658bba19d402183c71f523efc7e282150616476c52489b5053a053435384c70dfa208c3fa81650e36251442486150c2210c449c4165800e00546ba4157803e043c08180450062010c01080bf02260b447e580ff02ae0c1c0b289e11f6105964618fac82af3ea47e18fbf1f8a0a9410a830b147902fe087803102ae194c26b85dd017e0fac24c416397ba058c1bf86a682af0334176810f0062010c01081fd02ae409c82c903520ba22ac81e4157821e00840fe80310086055c8b6911321ae45cc186895b002a241a0abc0310086055c3a387ab02ca338445f91c682cb43fc51890cc82af051406682d105da011400389df054600540b28157111a27220fec3c70062010c0878021019a0bb416880ff04f20b4c1ab90190c5207f21abc045054e0d5c1eb863314790f5e10a820d06510d5e81485ab202d0b4e0038015141e36446c285151b0d09e6010810f0062010c13c87470f560b4c1ab89eb11890d5e86390d513624362169c2a71472041c18382d3219d09e60a282790062010c0878021019a0bb416880ff008a001c1ab80151b9a240c4b28db705520c3451e4357819a0b441768045054e0596018801502ae27240b285ed088e31dc2074279878e044c0188043021e008406682ed05a203fc25884c909a22234687801507ae0f6c1ab8405054e09e400389c7141d0d5e0a28357059a102428784450a9625b448b90d9061a431a222c9cb05520a9c4814405a07e40640fe82a913d61bfc5224357828a0d5c0058a070a9625b43df90c721aa329486c4357808a13ac97689c885db00c40898543034209ec63c849d088e19341bc825916aa06241ab829884f700c40d085430226132426882cd06f215c420285cb093640242b042798c66041a087c0dd0061033e32d80fa806300c47788113006214b40878031088a09e408780cf003e00c413d8fe4819f09e408786ad019e00c42f182ec84f3044c01882790a5b00948cf42798d5a043c0188015019e09e4222c8430c9a467a13dc021088909e613c91510a2a448a13cd12b1bc24564106800712b9043e0878031003e3f82087c0cf0226008401880cd04f2043c0ed919e84f300c48a88031022600543568279233a0a8c45f85b90f5614b43a342798d5a044c018827904f6196c00f8fb901e60a447f1427b84f200c413d82ed803e3f2213dc0310d5a033c13c827b05da252c00f8fe50a9e3f8a176c031141109ee00f8fb884f3044c01080ff0062033c356801504f2196c087845f0fb2201c066912b224a36e48948f41042a0aa437f80ed148a0bb449142798062005406786ad224609e4003827b22a618a48ab854f22a909ee28a8b01235109e66f085151b89033e018801f1fc21ab408980150ba60b5432b92bf006209e408780cf209609ec8858dc50d0b344c8a9427b85461a143d58b4b1bba25846dc42798d5a00542e982d50cae4afc018827b04f20aa434287ab0fb21d1a13dc03123421ab42e982d50cae4afc00a803105521a143d5827b1b8a20847a7427b806209ec89146ad804200c48744279a252195c8d3827900dd1a1691588b32249178e00f8a0d12963ee22c9c00d0016383a296c007001634da26cc7470f561f4c28e427b931e044a13cc00d1ed9036625880d8846b180c09c41139d5e289c2f182790bc6289c298827b0226136411a89d5144e11042f1423580860f1c11a852d201e28a44f8423589c61dac45c82fb046a404a296c65b088201bc84044d9822609ec51385310066010c2f1865b217e43143b5806f2105044e51385e304f20f1c2f18a2700860bd4298827b09b223f4019867508be)))) (q (q (ReplayFast.packedGroup 6 0x1b3450140bd84f20cbc85d908b04f2036418480190ed6097c32980bc84bf3e94455906e817b09e406c83090ed6150c24d849d09f642e434d90b70a8604cc25386b3088602f4204847904bd1dae3c585cb0c9a1daa3c5c5430e951dae5b586db88561b6c7d1474b893a12c405f8f9e81b30364367c0111449036600880d88d5342448098a311d6919fe849901514623ada283c5070d5917be8488a2f1d69141e184908a88eb196c037906888af115c24e40d9a14609e43a582f9002e0074283876b01b20be4283865b078e04cc2a1838d096213542668431059a1024215845d08e611d41e885ef0be61fec3ff86a9034a217492a867f0f2e41ba283c65b006617fc2a08a750d9e3a8c2588507137e25323b5c27905f2005c00e80d90a860e344aa84b105f6253475740d98ed60364838476b8cb601bc38d8d93200241bc3ff887907ca0c3437f83cf116a1b423a5c279003a005c3c5876b0eb61eb46cb90051d4e41841f2874b0b391eb651788ed10291e2e197854308ca422c85d8309145e3a8c75a820f24391dae3b59093006641823b5c74f0066364c800802b1d451d3e83889e320291bde79686ad1d0d1afe2ea89628d5b10ec468468b8962253213cc2792155197e41f8980886310c4838463ba4d2430213cc2790c7518fe4008ad88c7734a47cf45a18b422b222f1c3c3009104de1e081368b931c6c3ff84b914d20edc46e4279802209e22dbc3f3121909e685a907b04f2166e5128585886a156656f8405876620e21f5c7470e361c0c3df880924460b5a13cc27907d6101485085b71b3510162028d9d12ce402c1f2892b1d5a00648338033133642ca202c5590b0a001c40b8927080a36022c2c59b0b0a1d5c20283e51a8d166e6c0859b1f0915662e480190bc6001c1f287571f2618a42ac45e39a5235ca2e4c019098e17246cb812b1ae5172600385c8898f3e1480289dd20010fae13c83eb1b36001c1f2892b002e3aaa1f5c017098e178c31d8d47003a0fac6c9463b87ca001c00e8adf0fba10ec25c8ea31d6a18a632a806e8bc7178c6cb8d471b020c1c21d8a3115f20eec3e045e3800e00742e4402b842210ec518830715f21ee48f3922300550cf6837833d2181172639e91e50b92401483080330b3a424a2e4c73d23ca41a4019820f121e40543ad881484f309e48508d9b000e0f944958eab002e16de7cd84f709af1284792427989ae09e2263cd9d1d5a259c2634585902e16122cdc3e50ead16166b984c71d2509e613c90aa8ae3365c6d38d93115635ca13ccd9f1f3e09e427b4561861202fa2acc757243e1f721eac4b907a9135e26b8017003a14b42a78d931a8e0fae51283ea8a9f001c212454b9e3a41bc250887e89af005c00e854b09ae00cc83444d7944a10ac26b454b8fca14b451284d68a5b10ec75744d7884a13466d38d47145e365a264cadf07ca367a263c3e5125508ce2908232821f1304087446589b6232a181c43507fe20048ea865f0606472a079c0f315ea1bdc5314449916a2f9a222c65308832f9c1568b2488631b8475b4405887608443a7402b80560f321f5c06f0e0617242cb424b8006092a1edc3db1b4d00ae015807e87b7001479742c38d762432105c4b90149036e15186f30976036a0bcc6b3113105262e882c3029205e435c86b304150f5e260839887ab10ec10a8928877f10ec48e43578876264a1a9c4a112590d06291895e867b193c0374333905a266c75243298876212a17cc65b09b6235424e42f5854e229a176c3170282047a16fc52b215d0b5e52984390422207457c42d3862e0772155cc65253e014a13dc51f163109e62508f2883230a8c0c8427184ea26aa11ac4a11e5907f65798a7f1075076e1c490a48343128418588c082cb007c7f44163806242aa0a6c5a10ab1052e3ca87ec8063006c01841138c761842087c2a907a9036632d806e81af08dc42b846481a30c241838f90819f057c0924099963247244044031803e033c018804301a2026401080d70226415a04cc0d1019e00c404c865b00860f1c0a58e9f065200848118f192332113a068c0cf0042036406b81131f1a3a8401880430042036404c810f029a033c06b80150fb2044c22f82f502c64094068905a81b30084067814b02263a84010814b0226033c7c6810f01320534067803100860bd400a87d901b1044e0a6810f0132076c08940d982c6117c32d80d92049058e82e86292051052e04c80310a8609ec1c640d981a201bc81a40cf803e02640a680cf0226043c01083be819f044c04c814d0042033c018804301b2180c27188b9002a0bec08c850f0fb2052c48b8e2524ca3c4206cc10f029a00840678031008600543ec80d91f5e3fec5148fbe81b3044c0878099029a00840678031008600543ec87470f561efc0b181db226a0c3448b92670a1e3cdc6d780d90719058e8e39101241a44f20a6c03108820262067c113021e026401083bf013200c432d8235019d052e0f985b724e9033e089810f0132008401882f50cb6010c07f8015019e076c0a587d9226a26c40a6414b8cb605140a5913504220c3408b88e50a1e10ac5a1838d255610220a6c06f1f65052e0a288c70296084403789130d1636d20a5d0cf0c52450a06ec2910b35026600f8099006203744d780430a9e3be206ec0dd01323a7406b82ec81bb026401080310086) (q (ReplayFast.packedGroup 6 0x14b416f800d1e5a12e42f142df8066172431d906e8213422c032810904f3053c757827907760f0458290a284f3428c104c40502ed04fe4208904821308244ee802b0c0604fc084840e827f00ac30190b9027e42ea104c20904f200aa104c18f07fe00aa0f7c34b251a32540f7418f803a3e7a032c065215502fe16f90b080cb422c032802b049212ec095900d017e18041968a710eaa08140c784350b2a41a20c7ca71040a1804196875520ca0a8c0c783e5001e366a05fc065049204ac80680bf041210d48f6870909423cba104c4bb214a1744359801920ca0a8c37787cd102218f413440bf803202fa079c7df0ffe206453483b710fd033685d90b90412428a032c02b0c0603cc032887d0c0615cc06680330c1d033642f801906d10196079802b0c0627740328019081d0196079812b019a00ac1e384e50676019400c84c68677006419d40f3a11600ac3018019002e03cc20ac52b1f45103e295906c87ff42e407f906884170aa42b9885f04150db626082a910ce0b921b4d09320c20aa410543618972180c3d8413f897604fa1a3c2a70ab90cee066826305a2246c015860309761e1c92a879504da0bec18082050452065c244906f067641c2199c5d10be5042608490b684f3180c29590b6842f180c1c8839d047629ca0b7cda71d6e38f48388215049505a62958eb2829f10d421d8eaa817f033413182d1029e12ec05f90a920e210d44af87af0ee21a9205fc2a7078e033427286ff017e2a8c17d8346829f43148f690a6827f223c2b9885e81eb10a459284351d55019603280f481e703cc7ce40ff8c060db2079c6031f4a0db47c940d98026289205fc4c1017d03560b787010ffe2612068c7ff0f0900ae01590b4817b12942c0407998ca053c1ab402ba0f609e41e3802b07ea10d406881bb017a01e432b80d902ea40340b4836101aa084419980ff027e3e4a06ac53d01a9036603c80d1017a0f1c01583f5037610d413c8369042203cc19980ff14aa0ffc33a89c104221b0421a848501b2085c4db8a5f0962253442d856f05fe10542bc87071056149a1ffc2d1147e246c83088a121210efe4c68a548763488c1da863e81e73e5c079821720190da629e8a5480f30344015827900f20da41d883bf103616121dfc65b060622d437043b18cb61ed47514369931a035203cc0d1017a00ac199858500f2270410884350f020c241e08afe8667045c015422b87661ee48f392b8822f26342c240bd805609e405e8657022e0d8400e881b01a9045e13c802b01a2033405e8eaf01e6403408b89c1042f0364183868b136d045e13c802b14aa02f2079c2110d8210d42428103154e12c44a692011276474c2b78369082a1fe43cc87c681b3143c2a2876d060e403205ec3c700560fd406881bb086a09e400e80ff01b2196c1b2897308be045c05e821108b62994079906e822f196c8388431116a0c0a05eceb5017a3a8a06cc43501b2119428783ff1002479c1e683bb0b0903662c2800d13823cbc18486f681a300ac13c8017001e034206ac43508922c92068ca2501a2006432d849700de364a068c01901a2295440b897d14760a8c4b0886b15524032068c4970ae102f621a820f0fcd00ae85180d904f200ac19780bd0cb606bc3ec800d0a7a084406889f701aa085c258838d0a1e045c78a4217929a0c342f740d5a02a10bc009907081a3196c2a18013071a12c4370881a817b0cbc0d780bd0fb214f421d821101a208ac3ad894d11ca1fa406a8217200908ae80a83b1212503467d38f971f0a03441df894d1f463e94258822a817b00342a187d9065e004c03c843b042227dc7978507017a253447284b101aa232c37c906e817b0c244e040799d263adc75388ab1d4500ae06c8279017a00ac23c865b00f217fc2a08a7509621aa47574079817a09e406c802b08f2103c32d84d1066610ec2b089470bde12c4260838d11ce404c03c806f200117be37080132001158626889b11f090cce7498e9b06661ab223cc4790ac219fc0198a75096210a435645618eb627cc75380130f5911e62a1832f0bde1b6c21d821108f2158446584b1129a0f4417d87f9024a4a544d44479a12611e4214899121891b6e2f7832f1d4e3adc45586ad80263a8a2f7c32f0a863e9c7cb8e930ac20c2434588ca8057036405e82790bde00aa354c94d05f61c9417345ef881e0cbc268900d13623aba268d0151d6e1e847d3440f8a860e342588eaf129a0bec44b82e68057036405e8279081e1b6c015832f0bde143c33f875b09a21d1c39e89f307ca1f4c3c88ea71d361f743b092de8bdf0cbc2f7402b9ae63e5c7c2802b1d25103e05e827901b21b6c35486db065e19fc3ad86ad081e3a9a36dc543065e42ec2b085ef919612c42bb84d08ac31b6c2f785078a0e13042b08ea68db73e942838e9288eb2d0c58e838c817b09e423a80bc8d9b0c343a74475803211d212fc4110856102205ec27901b202f4007832f04be424c3ad895b0c1f0064830425f865e1b343ad840f0c1e194c12f460f865e1b3436d850f0e96183a12fc01904bd183e6b98f8507ca23c438d8adf0c1e2b9236dc32f0d9a127425886db0e9722ac00c90688db715dc6b9440f8dfe1d3c287874b0b96193436d840e8e9f106436846cd80321d3a27dc5430936127427d84e70b1e227223cc7470fa62a9415384c105f6) (ReplayFast.packedGroup 6 0x27da061ceb701863a1a10bca25159210e410b424fa146076e30380f5002a181c512809d0c06026c07a804b03b6224c38d881919761da486141db912640420e4c60703910276855860701ea005483d8607013a076c51286071376012a0edc1db20f60a3c127860702110a3e3038116849f3a8c8328a3b0fc61c6c39e900d10124a548f282d683b7181c04e803320d2181c02580f5013a17fc32c92bc8393026c07a81db00421dd480081c91595076e010907082c7289438d409b813a03d402581db0316045c04d90a32176147c0b18c851d5d026e1938c8101360c020edc53101e9027604e90aa8187147c6348819106a00546a3409da0f6012c08480f5018641a407a809d02c70054512409d8096058c04e86290679058e07a804b00de193c00f8fa2818741c4406806f0c9e430a04ec4bd0731026e127823b172a0a5c457404b81ea0054845811701ea030c025809b0042289475781630fc63214806850f06b1026e02580f501860084300838903b600cc836404b851e045c83d8a251d5e367c10884390e8e092c40a87030f7e211c17e922311b601fc04e809b087232cc0f5804b0c810a3e07a80c30212428c2ff8033071241b20edc60103b504f6292813c8187022c061816f8062425a0a4c031029104f658c87932471044601880f4818703d400a813d01864224790909312fa40142918ac08187045c07a813d022240340b1816f144a030c10bca251d56346474340c38fc6030c792416f87b63adc3f190a88223045c07a813d02223c9c6ce8ead2016001451890790c06008483389a5017d044607a90bb02222894061812b003e3c1a061c30b0a461c6c3a3874110321f4c3a480c30ed1044609e900c818704440618534827b04f400a80f4827b289407a813d02c642ec28f8c85022e3aba09eca2501ea428c845813d0c0605bc1cf85bb216e174c1f682c282df008400d801f042e05bc75690670d863e7210bcd931a8e1b0c6b9416f827a008400d801f042e0bb4215844702de0a3c194850f06aa178423743558bba4742194c34b16f20de2176c13d0042006c00f8c9f251a143c29f82ed051e17744b442ed9e5e38f4634923b12210a3e147906f1d6a21347d2428f851e0bb417a891b191a3c72176c9a51f250a3e74382f51d2508a617681248393128478e413d811604f45128015089506be4fe9094835b3c8c0028d98827b045c84590bb20f628bc7574117803603d2084c02101eb425c045d0b500cb022c01583a900ca04f407a8049011600ac06c81af022e4034084881b0a7a28644fb4109886a3adc83881091f4d045e06c8973086a42ec32d857b053a19f42e384ad103614f44fb811706da06b433489f509621a7415e838d0b16160a0d7c6cf01e90196045802b075203d406c80651446022c0158d27027a03d44fa881b0a7a22844fb40658092022c07a81af05f204f406c8064835f00441ed413d835e03d6045802b07520a3c09e80490116196c07a413d851e005c85d832907ea072485b808b0056012432d857b057a0c9c637813d09590726015808b0092196c00c867d0b8e0c9c63783c71996156c1c8839519de08a4480800f03920dbc1ad805f0a76024c22a89210aad0ca6806829ba41e01da032ceaf217241a421d8064851f0a6c851413d851e09d4448813d11510a6e015808b1a4e42e4024802b0116138c17d88b90a1e42ec20c8bb0822f0c9c2568c6f06a9022e85a83690b0a022c4e04109842a0ca41d88afa811700ac024829b06d2022c8068585022e06bc0848eaf0b4a41a2084c1af0fb218040088e931f5a04244e743b787662b621b4c29b00920cbc851429b83ea0a6a1a0c4151f490a6e84583410536012421a83691d5e42ec8348079088a42e21b4c435002613221a0d08b068242ec14d90a30056180c85b8eaf20d214ac03c90b88683175485180490056180c16fc287216d05263018148855b0f94055c41701550a6e14d800f0b350a6e8458017005600648518f9f0ffa41a2104c41f08a505a60b48a8c81eb10d41fa80f502d30ab45f3414f8a8619ea0a4c54316d6325422e858f08f5033621b8208809342d402490aa80cb0d5c423926b0e8e0eec1e6404980ca00ac1d48149009201940668169201a39f40a7895f0b423e6a0a7c435029e3e6c85280190976419424785d10d66197c40841698caa00ac0e5867d21763e7c8f691fc82930124032802b075205241d480cc809301940b480491a4e00aa105c7851b450126015820b009209e66948fa4809310ec30184b90f0e01241e1871a841710ec038802b0ef2082c00e8369001a001c0088f2d14760f546d3420b8c06320433e8af70c9e093c00e821704760e4c14d872c82d30194105802b0c0609e40b48eb484f31de475b86031d66193c399867d05f63a6c2918b0c841701940158d270056019400c82df002e10ac3bc8279041643147d283412025082e3bc8603097201241e884a10ff648ec783854b04163cba13cc60304f219f21b4c5c90e362b7c1db90c509d2404a16fc02b00ca00643bc8603251a143c00b82df04f3193c13c42df8ef21ccc17d82df19ea0f940078da7161a369216fcfa7161a3e9213ccfa32182430c105906c80cb01948554109842a10ec15282ab191a0ed44ac406580ca00ac08482df04f10cee4a18176865b128474342df85be00cc664906885bf))) (q (ReplayFast.packedGroup 6 0x9c21a0c2a30b710cde3858eea865b44644ee8fb6864310d4378926b23de0edc1e6414b82962522178c00b1385064677c8ff1041a064201cc2a30071091e183824685db40ac378903a85bf0b7c88d403f807e077a16fd1491dce463c4a5918c85b71d944f088f280731e8c25d803885870c243e7427985f60814870425794f207cc0df836e84ab047c1a68a80846b087c2fe872103c6086e0f68321008d009e0f28026842f16ec161412d8c9204b20d7c03108e9063e002893682df16d4249406188fa018209fc08b213104de00c804881e7164436c40d58c9a492201bceaf01aa42ac02480f3009641ac01b873120d900de02480f3006e418c025906b0086419478e90710a3e206c56041358bfe0e22079c037212e0bb407985fd216e493c09a8043214504d607990b7002a289409a85fd0e8e1eac3e9852b026e424c26c90c4826f1c6c40c9307149a147411a41358c9e210a079d0b70e6242dc01b80f3008641dc8548135210e06bc4ab41358086193c7928015042e366a079c015144a42ec28f8ac11e51038621c820d13e62c043a3870b01c2211c09a8614806f035401b90aa81d72c141e081768077173c6814037806e01248344037807600dc21b80eb097204dc59240eb93ea0332074c3c107762c1201bc037007603ac04590b7009241ec10680e8806f022c85b803b01d600dc3868883096215fa075d0bb00fb10dc09f403ba16e01f401d40e98b9e192c38686b30ece1a7c215825480fb1cc4045403ba16e00ec03e80eb2146022c2e785fb01d103ae0b7907a80fb01f404585cf0bfa03a6681908a80fb022c2fe807d01e6429a03ec0ff217100ee0c7808a807348f493591dd07a100de287852111be13e2001c4b1053a00043ac873d252a025c00183c9007600e40c680eb01d201ea001c29d000600043ac8097049601f40c68143242a00da10bc821089d082e2fd8c1a836f113494640d58062035484b41118d360de206ac7c301160354209907a81b3173c16f40d5822200c484b804901b2109c02480d901aa063e85b80d32145035606c8653086e0354834820d2116175c85d90b70b9a22043b387b90c2e2b7206cc031212e27b406c9069211605be85c894b2175036632d85cf01aa4a1c85140d5a0d202fe21b865b01a901267578049215605bc0c780d9017e06dc4c680130cb6082c21b871b0ffe03441728da48417022c1cf90a2836f036402490b1036e428421b8f27001a2afa0dbc0bf0092022c2ed85fb1249036606c8eae82c73e74084c0311f31036606c835481df1f644c540d9817e036421b80130fb2132206cc08b2522428a024c0bf01de00740248e93002600846a380d91d51012608484850092085a084c18f02124bd42ef80130fb220a40b190770bf60b6a0b1c485078e058c16086550f7a09f497a8cd1003a177c87383350d3e36cc11784ff0cce13842c788ce82c7004c3ec87470f7e0b0432a827d0582177c0db821a8213058c97a8cd10582195400990ed04fa1ef401087d905f6427c83a896f200e205418e82050cce0bc40db804681df03bc084801d04f10426010909c81df03bc0c791e30b9103be084820b02c6095c3ec8021212a03bc84f425782c6005484a909f0a3e112c68d4163803a00847cc41098026095c25c81090bf6058c3c342db9a0641fa12bc109017e010c2fd85db1a06426a105c0bf0416042210dc2fb06260c740ea8047040a19da10bc021042d084e348838c8123180c57b835b01224a32105c5db133d04ae14e8abc820f16340b540bfa11602fc75740d9865a13da05fc0d9017e0d5400990a3086e132205fc0d906aa022c2fd80bf020e2dac215854306d2004c38d87ff0415041e06c8355011602fc0838653073d041e09580bf07da0d5400e81072026400c80a85ab1f09041e04585fb12d6041c14782131f4616ac86041079f4e041c8624213a10228e47ca412b86aa022c2fe80bf0bb60b7a05fc98d07da0d5405f90ab1a5200747cd83d51f4d02fe1aa808b0bf60fb40958213216641e400e8f9d0b5602fa109c08b0bf634a4109852b003a3e8a109cd29011617ec38d8949003a3e92095c355011617ec113801d00260c0417d812b1f3a36741f280bf040713043f08aa48257022c009801d0bf604ac6b9834107ca12e43ee412b8116089c18082fb00260c3c2cf85fb0bb604ac25d833707de14ac80883210426295c10d8257036e080c346829d085617dc13683e305b61f321f7cda5046a13da19bc33712910fb61aa808b0e6242da1c5c50f06d10226044916e840717f42cf83ed061e0e2c52b820287db176c2fe82270b3e120c0f183210427084c33b804687b719340b4c43702d1068e359864d0cda068c35743d5886e2fd21d8c3ef0fb90d868ad836122cd0e7e2ed9286873310ec3c2438f899616021b6c50f0a650da632684570c410d66208899d04950d560109096867b025c12581d100f6079c1c74329893e0282176c04b21690b5e7a98dc707ca4c4214bd1d3079e0f946de428f8c9a4aca127c5db05a902b605686c6842f012c84c41db87ca073a0e4c0ed08d1045e260868302a5030e75e8bfa813b1d4c2f9409b8c92124409640838106204a039cd610be5019666a8b428097181c032816f2156181c02580f5013a01cc30380f50136045c0e481db201a39f4127821701861d8c3f181450022) (q (ReplayFast.packedGroup 6 0x27b46f243299abe35ac678888684bf36ec112c0c100aa1f641128e4901d6097c72889ed092e395212fc3e50fba12c455387470f7e097c24b89ed1ce5097e82589ed121e39a2112c0c100aa1f64112825f01d60f94098915084bf03ac1f281310e8e1f742588aa714b2412a112c0c100aa1f641f280eb224604c620b871b0fba20243f984b116320f14287832881d70f941d840c1818203ac69d8dbb1b8e1f648e488090262105c0538deb06121e7c6a980171af1053e6bd84651bdd04c66f0830912ae1e7c1e840eb81820154098814f1ca60f943ec871b0fba20242588e6701d639d4326849d0a1e0ff43ec8e791bfa0c2400b879f150d053e7248131844a030402a813107ca1f648e487dd10121fcc258814f22a104c63ec83e523921f7440487f30962053c098803d234504c60988f6e844b030402a83e50fb21c6c3ee88090fe612c4891814f882e2c6427983c481b71934096849c8183030406d80551b8e053c3ec874714b236220a7c7d90a861d1c3e98225029e0da46f98df1054a4b7a112c5fb1bd62a7c6f240db818201543ec80db1ca6097c2a1822516d6053c1b4842b1d063a043c28309151d08962fd8e791ce6255c45581cf9bfa005c71140db8fb2015406080db07ca153c3ee842b096231e47a9903922ca193424e850f0c6649920b8c5fb22c5036e3a38a590a9e10ac1f287dd096231e48e487f301b600f482a4103854a472a06dc1311e3503066dd80550fb2443c1f287470a9e1f743e9842b096231e406086330e7d030689a864d093a44dc069812c80ab03046f180c100aa036c69d8d6909421f648e488dd0fe6376c355847a81b71f642e485ff0449030608180550182036c8cd91b1092e1cc48d740dba2b61f642a7842b0fca17fc8268cf1241646ca060c7d900aa040c06083e501b61124250892d10a612c420d8e511cae396424b857f0e1a395206dc3e50fb205c425080db106a153c40c87f318d20f141fb8e6681b70f9425088530966036c36091c90e82153c40c87f30e8a31a41e280c707ee107466e8529060e23c409487290ee505c670983e52392153c3ee881910121fcc0b8848d078a0fdc7b34171890e0ef41fe8f66818303040b88f528183073c25080c108f2097e718874714b1081e287825e839f17242ff920b1ef1040e89680551b7639241f287d902063d14250883508bd063638d87f30789040e1f28f4509421bac8e4923b0a9e1fcc634842b078a143c208840681830f943f28941085610443c287f107890156081915b0206116c3ec82071bc60154736403d861200f4515405587ca472422a87f3236a00f63a387d31e661cdc18492df102a2ab40c6803d039e030402a83c4840f1f647088d671ee604c61f291c910f204c2081c1030fb23d4c250820708a6472440c841b18d2373428f8dc4883712841f291c90fe616fc1e242078fb2371c0b8c4791ca5040e081845b0fb2115c10384a105060a0420d871b0e8220643a28c69018e05c421e897f0ed2412a21ecd91029a37820b8c8dd096e12cc3a387bf0e3621e43f983e50a9e0f141fb8461209605c4183895b19d6499c21e441b840e12843ec841b08d2350c3fb8d2e88d336240d08dea883712841f28853096611e42758e3111e21c6c4ad87410a9e1fcc40c820d0e8a0f146348769018e2dd421e42078fb235a41f284688207116c23a87d90206081c250841b1a6e25fc6a1441b8942472426188dd0fe6106c6f0841708f71564216c3c90789106e4ab897f07a3354400b8d76840f35946b883d11a55040e3ec83e5040e128406d81031cf21f644ab897f1bf6005c70f410387ca128442984b70966040c8e4836d0e82153c40c87f310f20a0c140874518d20f140638417083605c46758528840f081c7078e19051325fc28f871b077a154a103c3e52392153c3ee88090fe621e40988f6f17a22f3420b842d07fa128c1e241318e061cdc3a387d306124b7c3658a2b102a2ab4150829f040e06340f48289007a4b3c098447588b61f6423a847a82e31d1c3e9830925be144c40a86cb054205c223dc9dd1af237ac4ab80171aa511d64ee87d908ea11e473c8e2312ae005c6fe447989424724913825e88eb0f943ec84698b921d1c3ee8f771ef21f4c2588f7b0c921acc2e8851b25bd116e8968e491e8a128422d84691b8610bc6dc44698fb20f9438d845f8fe616c41e2445b9e8a1f642508911247631a42878dbb04bf1c6c3f983e50a9e097c1e244578fb2115c22a915a88af1f6422b871b0e8220643a28f530942032c81c81290ed2396a22bc7d90ce628aa22aca2b061246d2229ce5112fe396a226c5e71db111267058f4f07ca105c3ab8b0508923c2a12ac4a104fe47243a088190e8a31a4065850f024e09540914449802e3a221b6c4a123921d0451588190e8a0bec1b68c68888f37dc4ab8e1888631284217c51f0a15107e896841993ba3ef220ac921126a327a207c65309e1101610f81de87ff3f847f98fcb1fea3a5c2e08fee81bf037c3a343ef83da061412881dc862f07c418b862484370a8c2a841df83c6086c0ef43ed88fe17c21ead141225e449c72583d1882e147c0059210879b083430643c18de249ac8f789b8804f061c0138188876f0e248d84379871237c21b7cdbb226e001c36b435b83f206121aad13f14962684767434fa3421c2c7784271869e) (ReplayFast.packedGroup 6 0xde43858d56812f1f646ed8de70fd63794070801b1aa500f601a8dc7006a36ec02a80351ba200f404b89dd0183007c6bc403d80aa00d46e88031018234e46958d431a6e1aac01e40c1812e1f640608d7106121e7c00f8d5c81831f6400f8deb06121e7c2188d76812f00c46f1403d8942179402d4035806a443c01a803d00aa446c04b87d9135e010c2ff86c1003604e41c48354812f392406087d9012e031c3f591231e8a16c489b91330556293c76680171f79031e7a3913f149e007c7e040c1806244b204bc0310bba448c8968f450b62128438d88dd0fe6035c41b4035807a01543ec80c1229200d44d785ff018e1d1c38d87030f561efc40c92230332010c2ff803100360e248b18edd079a222c6548cad22e21e5c9198097241a22cc933807b091a06a40f4836302160cf201ac0c1006a394a063c3891cad00d602a803d018245243ec80c700021ddc38d87f30e8e211c3df87ab0062458c1078a0b0f2e48cc40a8197034a069c0d481e503d20d8c0c1827f0206222c8aa8f570192105c01a83c482071c6c3f9880903321b041c48d151ea632842df8b190a22128411b8839078a119c46e40c78fd64592060c03d0fb2030406389af020a010c2ff8afd020504164d7810513ba1c0c91187470f7e1eac02185ff00360e241e688f1102a064c0cb82ff05fa06a41528f031a3a347c19e41058bfe00c400d838902261c2c77a40c78fb2031c38d88190e8e1efc08281710355040e1c48e81020639ea0d5ce671c2639cc634820f01c22c04487850f03aa37f471188891c6105c63f584271d021c2c00d8e00820b00c473640c78fb2031c0b881050e8e1eac0d5871b0fe6202440c91a11ef2343468491bd082e2c642508b0110720f142888463091504163a387ab0bba07448ce919f041e2c040cb8fe1053a1374359810483a31c6c40484171632145c288801f05e21c6c3f98f7519fa34047f784a105461e7c4a9873b108a12d41e282ff05fa0a040d383e7048505c63ec87eb084e17643a387ab02e206ae3628a7f114905c638d87f323563dfc20b88390942237406bc42b12620f12063c7d9018e035a089c0312365035e01891af16020592063c5f900620eda060c0551cbe00f402a87d901821f6406380d702261ecc8c641138e8e1eac1528197041e462206bc4270fb21c6c40c87310e3a123428780a9066e4652063c7470f56031c19785ff2306482c10788bd230d031e4f68731230903067af80c1022645dc38d881918d21284245857500021ddc06387f30e8e217c42387bf0f56105c2888839078a0f9c1f481712312035c10787972466119c0cb81a703d206aa0b8c6752312083c5808a0b103d044e06091770c0e1c6c40c8c690942122c2ba80010eee031c3f9874710be1eac20b851110720f141f383e9084e035c233871f101610fc3e48933116607a40f381aa81af1c9c3958ccf054a1a02060d18113da45dc38d88090e8e1eac58c850f018246241078197054a4632060c46523122c047eb403d80aa030401e8e530fb2397c06b8031022639c44ee801f1c4d044e021811313ba255c1848815041e05566ff80171c49044e02180311cde22ac00f8e2081af1f6406b801b088d035e3ec8e790062399c1848ad114562ab440a82a1053e0a0c11f81eb25b22b0c471403d818201543ec8155007a4524018871b1012035c7a88f5b04f63d3a06bc1d102e200c406b84a112fe1a1206bc71b10121d1c42387ab193a457c64c914f22ba2c6410780d70f2e20548b081a50d92044c04f41d18e361fcc2ec8199094223742589151082e20e449783c4833300c48ad405789b6036a01ec7d9033200f47bd895700363a3201ec0010eee1c6c3f987470f7e1eac01e82250942006c12f88150326065c0e882650192032c01a80570789097e1068efc844b00c48da403d8062255c01e801b1de505563ec82252292010c7a9815502e3344c8b74155808600c40aa8171193a32648ae80d722c105c638d8819008631a4287801b1a2605c476d820d0756092a0aac0430bba344c8b5817102a9035e3a388470f7e1eac107879724661bfc40a8ae3034e06a40f48611060a035a112c7d903320894021803104be46d44ee82cb803e3fd212fc031061200f43cf8815041e007c7f5422580863dec184879f102a083c00f8f1083331f644d9918e807b1c6c40c8c690942122c2ba80010eee031c3f9874710ee1f4c18492df007a144c1358aad0d960a8414f83e707d20a0c0f382428183392402a87d90182066488a8f3d221644240188ac32219066602a814f018201543ec871b103208940cc825f0dae44c212fc7d90e36202440c825f0942007c1659307228620f47e242cb9f7220f489441998e36206411283d505963d0c00f81991f7612c4151884485971c6c404881904be128424584b1033319242ee87470f56062c00f86b30afe1a8c14e8199070220ec0ca82cb04fe06941cd81ff0305097e7a5827b1e81089688c8f3f2242341c88b40c180aa03040a7c03122350306060910d1e7a4424021920900363b2448889eb2476092c2d78c68818344b488d801f0831015602a87d9018208940a7832f1a6e156421a89ed1a79053e11280c100aa097c1978dc70fb20ec41788329077a0c1c66f8cf124ca143c4f6814e877b27b46c543b18fb22a9c25883b11602295421483d08763))))) (q (q (q (ReplayFast.packedGroup 6 0x1043e581cd017601ec03983e520ae02ac197904a80f7010471a807b1c6502ee6c6807b077902c603280410f9602c40e681fe8163019402087cb01620f9405d8041039a0f9432d80eb00de3da40988e148177010432d806f0e821f7403987450962021c059c1cd1cf502c60e6865b00de01cc6f640878252239c1c6849f0a1e032c47f926480f7083c1268291053a0b8c8e582fb23d501ce3a387ab049a0a4414e82e3032a0bec0d28aad03ca060a032c041006200942c3827f00ca447481987cb1b7e3d1c72583e5122204a43ee8745096215ac065406580ca01043e58025002e196c3a3844f1df10196012913500ca009402087cb0cb60f7c03791ba80cb0094018818b226a008c0128031231600940e882b30d62134c258865b0b0e1744278828d0c0a01942e880410f96196c15e8717046209f43bf82fb03d1019619a804705ce06fc3228ec08083196c032804100d30c9c6738b4f0af643841f7837d008d019e1f2859880cb062c0328041137a138c0f98e050cca0a2c18d8275043e094c11d40658cb601044de81f3051a1b1c032866300d901060208063804a44d202fc5cf155e17d432183f28083009432d805f0082150c1098587084204ec145806d120207e2020c05f0082019a026c00d0bcd0106008800f004a196c018922d038a028c14581f701fa01040d78537038e16ec27e804d00c601a42e68339081501a62e38072808348b4146822500ca028c0fb81c5001e009432d85d109e20af407986b70b8a134c16680690166010403940678b0e0a3411280650316072c02f806700620cbc012865b01620b9c14e82bb07020df401181af0a6e071c2dd84fd00f6069437a81950d8e01b43d380870806479469291bb2386167482840b18b0e0a34112839500ca062c0e5805f00ce009401883750162008c08084d5099a0b3423b806908160eb402082f68163161c146822506ee017c19781cb21ce01940c580670062009432d8017035e14dc0e385bb09fa01ec37a86c700da021c2018d251fe2462c8dd91c307ae470203dc537065e061403d80bb0b12059a03dcbe908ee2a14871840a80cf0cbc32d80310ba2161c105828d05f201941128023057a09f44c090e70d6e05b426982cd08ee01a420480af11b1017e012865b02ea003c03d80110efa084c29d8067038e13f4280922d038a028c145804d03f2017c4804067804a0044007877d04260acc0d481f900ce0b8c14681aa80cf0c4c08c80470162019a0d4c65b057a06a203dc07b02ea06f401283150e26196c0e280a3039a089418f82e714420aec2e381af0a72071c2dd84fd13d106f60ba802500f600440e8407b82ea01ec15981bc80f7009432d82b306ca03f40ba8031038a028c0f281f9057a09f417d918b03a61ee491191e70d6212c400783cf07c6013404a8ef9041a02fc03d904b028a3f8a0dec71306e606aa0bac1bd02ea06f438981eb044b161c14587d483d706f401281ea83ff196c018806f231107ae18f82e70cb60b8c1c08a130bf20aec1b981af0a72071c2dd84fd0b8e14bc282890c837b161c146828b0faa0094018918b004a196c0de82bd04fa0c7435884b10fb215dc6f341e9955a2c9421581e50c6a17a40c24065997e01920dec031004a06f48c58ef9017e467a0dec025002e07440de81e78062462a0e8c1af0062234c35841af968618740d741bd802e33bc2c380250cb6062c480831d037a0b9c09281c706fa143c27e919f060646ec2e785cd03a21bd402f85f30c32024a0e8c017004a3fc40c281a52382099c6f341c780621bea056c1f9015a011a0deccef063a14ec09241ab808e07e40de41a9863a09f20ccc00b001a385a0cbc00b001a3832089c1c510e6028a01ec03d02260576005800d1c1105560e288a90145040e0e280a3020622a2089c03d006a44d4051922d099e071c085c6d7226d03563719046807b00d400a80d5021600f401a811302ba05540068e15065e0c8470741558bce1ea43a386f102a905760ae800d1216478c0088e0282bb028c0f2922d04fe071458b85e713fe1ea43a38a010de20bec8278dff02ba3892089c1130069035601e800b0e82484c01a922d04fe09ac18387470f5605cc3d482f10bce065c4f68fef002e03547804197806a48b413f800b0f52044c8278ef70016005c7f5836d1e21044e39881128217397c01a922d04fe071458b800b0f520bc451586c505f60c1c08590431fb205742f38ee88217040c8c6403d807a39e40b88034807b042c00591c90e821d1c40492130f5605cc01a800b13660bc43d4803d032e471c8d680970225065e08191be807b002c01a8b190bce143c01e810308ca3fea085c10b006a065c01a819913661c6c3a38e711c32206437884a110fe39fc0818e84833300d47328957001e37e2085c0350216065e4288171838a0872081c1030225042e178810b02e2044c01a417182e226cc8df4171806a48b4081827f0dae28ac184861f04aa3e0a085c0350216044e05183a32459042e36b810b020646dc1848054821746e4184810594de2ab2081c1c501461acc58b890903fd038625e834681af005c7f840d5884e3bda064c5e71df1031e0018a8c812f17ec06a40558ba219243a387d3145609b413f829d13ca1e3452e403d9ffe005c7824035806a371c01e803500aa37446dd8097135e17fc3ec801b0712) (ReplayFast.packedGroup 6 0x10401e80591cda193420985851ce503ae21a844081af010407880d71ca616fc25080dd91ba1c6c694886f097220243f98837014e13141e240c98bfa296c06483170809035e06e80d7008203c402c915b0b7e1934437841322c50396326841281bb010401a80f1221e179c0078ed881af010472940cb808200f2064c99703e208d201fd01f0526180401f81f104e100fe01f818880b301647bb408580223c3a041d01f1c0a287c0e08697031101a67bd84271ef1016603480850c0625e40428059008601a4020818b0036005404181e5237639d477c8de7042a0d6402e40839c0a287c1bb823b04a2227a02cd18b00820214034860300b2459407f808324164702041c04100b239d48b2808323860684828408380820214034860300b2459401c819901063fc425080c881070104034808503321214301818b0b9e04341ef83170cba10140e186b9155e17d438d864307c61ffc37680828193005c8d281ee818f005c7734059a36201a40428603081e003402c89a52381031643d81e0817f180c20786570a8227b41b58c95081a15a41dc80a0816f211c1ab40b18a6e06da042c0b100d201040c589bd169e0a6455b834d016e021487040b1a33e02c405f81991cea1c6c40487f32362128420b88dd078a0fec25883e30856462c2e983e0817f066473a871b0fe646c4250841711ba10b441b40bb8f9600540cb40b1a33e016401880690082062c05d80b1243626f45a7834914f20a640d2834d016e438400b8205032616e43d582a323de3ff47fb8f8d00ee3f6a05dc0b100d20164020818b0b720a8c7f889bd169e005c18b8298816300c48c58059033202c473a40b385461e7c4ae81c905f608140a181dd03e21a82058c7a91fe2005c0088ef91bce031c0fe40a590f6394a048c015006901a6034913480df004474c406980b201a40378011032101be007806980b23ddc6f380050f52035c0644059a2ca010602083a900b101960df818504b60272020c04100b201bc148864f049a3bfc18d8311008e28b435e8241028d010602c8041203e018c03280a519ce011c10f831b172a105450f827d04ee05fc236404180b201040348065016202448d890510fb22b32048cce70c061e3c6408af703da0e0c023879d115e0ac4413853f012102c602c80650082006c8d88de72316213c69383e5125a4702052cce71c0a0c040f6863080d3339c0f98979169e29e42e580690d8e0974023831b21c20df413e4059804a016489a40038006323202cc02500b2006c00a87d9019101667bb8059001e0034064405980b23ddc25087d91bce462c2f38ef909ee035a046c5fb01522fa422882310ac618e438c854c80b3009402c407b852248b2032c059233e3ddc00684a112fe470a031c28b16a101668d880418cb6010402c807500ca018c193878f18de33bc1f7804680cb0cac2a2895480c700940f3865b00b201d4020803100c6150c5a1889b16ce047c03d806509f501ee2a18b43071a1b742fd865b0062005c072824d0426182c1d7845d0811019632d805900ea1abc2a1838d00ca0934148868f0cdd019602c85430236196c03a804116862d9c088811f04260ebc046840880c7018c0128041033201948cf8e75017e105c77c8017024206ba032c0650522016432d80750d5e307a032c0590082103c032860480eb0a3417940658b0e0a2c146865b006206a402381bf0c8a0614484833325e21adc2e280f70c6a159c239800f07e5016602c803100ca0094822406f83da06fc6eb405980b201bc02c807500ca016432d807b2096138c0be8ce7063602c4828407b8cb60164209804100ca009482b8d8d055a38d2032c05900de016403a8041006201ec0cb805900620194043c0251ec5019605980650166196c20980310176373c8bd917f22f20e84126891110f6218414e87450f56065404381a50962375c05288a922f902ee0598031082e02ec1d088091332463a05dc0311bb2375406e813c816701040188e5e80f7016403d806f8abe0a44037407b80b201ec03ac02500e901ee32d805900f602cc05d84e302fa339c18d80b11eed02ee32d8413004a3df46b682ad1ed502ce0208e1280f7010402c865b00f6138c0be806519ce0c6c73a80b1852202c203dc0410f9601ec059807307ca00946ef40b380820094735407b80b201043e5865b08261c6c3ff8809004a1ac403d84b1082e188c4cc8df28163375c0f688f7048901ee69f84971cf501d632d8031245a01bc80f828d0516011c18d82e70e660aec15e86b111a606ba037c65b08262e9c03a406589c622e417d893c80b30094037903300de00c488d804100de057403280251e8e0164725406f80ca0094020806f0332196c00788071d4101be01280312316019401280b100de02cc7b581cd00f502ce01281cd07823df2037c041004a066432d806f00b202ca058c041004a06640588f81001e28a474740b1808200940588059a45a0714051827f00b102c6741830d020901ee32d85410bfe29d410984f102de1b9a02cc1e502522444039873d0e8a0f8c39c805901890196032807b004a40ca03dc065006201ec012911c80f7019402087cb00f60f940588073004a3d1a039c91100e61f72058c0251c9501ee0128dbe80e71d14258808680cb019401880b100e641141268291053a0b8c17d81cd23b2410a039c0b100ca)) (q (ReplayFast.packedGroup 6 0x25ec096817f0b460a8c7f0402d8c9600b48d040b38136448c037809b002a1f642f3801b1de102b60209151013701bc00a809b015a02ec05940c1869226f490d89db02420e5435981150262438205dca79034a26f413f80bb000a035a05dc341018102ce02c80ad0242026c0378015017602cc00288350dae2064071801b0942122c258812906de179c77d40e38062006c89685e71de502ee04d804100de00540c5800d003602cc41a88190f5202ec2509307059502ee018801f11d102ce00687a9018102b6020806f078e016405d85d3002a00d4960809b015a20d440c80e309421d44983905501660b2a071c83500b200c42e992c1101239b48da8995209a02cc0b240ad808201bc02c85d3002a00d496080311bc6128469d842f1bd5026e020806f002a016404d80ad24360d246e387d914f206944ed81f302420e442e987470e062bcc3d58737053a064c10290e1130e05e43638095031e006c00f83fe815b01bc00a87d90082006c226910e813701bc2e98041002a016401a92c11b8e00c402088351032342c8ad406f80de45dc04d806f015a038c0f9811b01ce4682071c10b0236038c0378100821702b403791a081c701bc89180590236026c090806f015a46841528247209604ec1928ae10a8a2a9c252812501c6042a09dc06f015a4684006834f2346005c00783091fc2376c1f282028237010403791508217058427340ad80de026c02c8649015a04842e886b3072a04c4085813b222e046c4bc413b80de042c02c80ad02aa373c00289c322f1046e300813b1379042e02c8649013604842e886b3026202b409681a5072a046c085897b027604f2085c0590d661744324870f0252042c34f83e309be243209ec0ad00b21814295411b80b202b40aa87d90c92026c09085d10d6604c41ca840f023625ec302813b822a4382098c37d0c5d046e02c812d034a048435985d10c921c3c200869e822b174432483a502f1042e35985d10c921c3c09483cb0d3d02b602c864900de026c2eb80ad14b6048435983950e2e1a7c34e829d06ea0b242588fd5021645fc16a834522ea143c00693188217026c020806f228a0d2488b92df0a2a1f3477192d3001e2fec6e740ad8bae016404d864914b6048435983950e2e1a7c34e829d06ea0b241be84b10dde02b42fc82d5068a120431c86d30a9210ac32881a50d0d02b63e68059053a01bc020897b04fe09a48a8406f813601bc02c921b015a048408d8131022a0034085413180b2192c2e886b302aa1c3c094869f09620a7409681a5032a1eac9358297223504b6454818482531c3c2bf411b823602b400687470de2462208dc05901360484056811500de046c916815504fe0034362812c8237046c094800d025b1d1c37891bc8253016432585d10d661f6438787030c5a4b82090ca5b03f20d6c0c481bf0d29046e3ec86d6823346447ee8961208d045604d806f0082045490d910e822b0104056800d017b1d1c3789162815b01bc398805880df026c03780ad022a0d2453c81a51dce00343a387ab14864622056c06f017a026c02c811512f2276c4de8b4f069229e42e3829504ea438405683a502f207cc073918c822b01bc05e918f22360c2400687ee80df02f404d806f03e6028c3ec8a79034a26f413f80d7945609e40ad40ad84ea43840f9839504ba269c056806b0276045408c406f8236035c05e806f001a0334766406f838a087400687a90bce01ba08dc00f01af02f4006811b01ae0f940bb8ecd13663bf208dc00d002e046c3d48fbc8237005c00689b30f523fd206bcdbb136637aa05ec0bd01ad04662118471012502f604d80bd03e6028c04d80bd0082003408c8dc707ca05dc76c411980b229e40d289bd052a2d3c0f9804104ae1b1c04a81db1b8d02f605e8041221e003c0068041089902f605e8041001a456c5619168817b02f4079c041221d02f600680410bce02f400b8ed8817b003438d87ff00b219340208dc71f96188c53082d70962459c0d280bd0931031e21b87ff101221643e8409b813645dc07980c70136065c065860109b22e9c8c640f38136035a063c09b018e397c8c784312301031e04d819701ae016432680f30826397c8c79189023237440aa87a9231a3f5c2e080c68233105c41a83311012410439a80b31dce044600b8fd681e7032c06bc0412291026e06b859301e6026c020803d0e8e1eac3e98173174e4682082c64b082504068cd80fd8942198204dc0fd01e6035c2c980590e8e1f4c04d904b1cce468c0d0830b23361e7c39f8fe100ae468204dc09b0dae468204dc041233a1c6c3ff8703007a01640c585d102aa165c6ed8ef10c46026c258919b00aa04b469482fb161e3f8207ec0f301ae010401e85930e8e1eac3e98173234203de2de80588137003c253864d081e174435981a300ae026c25282290b02057c1c381c3165103ce02080d722a1037621b820d11f6219437240d781ae03cc00684a10ea2037407b8e73086a0cec38481ce81bb105c06e40f7808200f402c818b019238c2079c04101ae00f402c885501e61d1c3d587d301ee105c43791af02e616f48d940f790aa03cc3a387d30f56010401e80590c9a105c437841301ee05cc8de40f7808200f420b886f00b21934209871b10122e9c8df83fd07f6029c4ca850f0bd6413c2328fef001e02cc6f240f390aa) (q (ReplayFast.packedGroup 6 0xd601a8089005a00a400188bb00820b7c03380110fb2179c016800300b2025c45d804100a9019e02c802d012e193403080910de2019c935854304e61e6a048c09105863a62048c8ab1df9018677b91bf129646f201ac02d065e02240148041229201640168097006a010403080111db21bc493583991b8d01a6020916680c3010403480411eb2013476f40358082458a014c029006a0184088802d13ba4602030c089005201640308731006a024400787d91385024600b809a806b01048a480410052018402c87310112458c00b820f0082000c016805902420e5439885ff0412191c0c582d109ca003c01a8fcb055213045208adb153a0e143048aa280c3005c016800300b204840148061012202240568093041e1d9418480a51fbd02b600b8003005a01640908061001e1f644e1809a814b00b44ee91b48137026c7fc8f1101fa3faa04dc02d13ba46ba048c029001e0104001802d00b2048403087d9017901a67e5804107ae45a201ad1611eb2372c3c18fd08053022402c800302420e54016864d012e005c0078035005202e42a0836b0b661aec25289fb126a0284338842b02f612c42fb81a502fe01a40738119095e15f4470406980821f64592914a8053000c00b8059005a022401a800f0fb2025c0348029023233c4820402980ce00a201ac017001e025c32681210266150c01a8621093a0624252866909ce16b42db4067805a000c45d80410c661f3a014c059005a000c00b800f012e04840c5806700523fba033c7d903ca00d43ed87c520b23e2c78c80671b1501a604480412292005c00787d9008201a40c281a51b8e459c1338fca80d3016401680031176025c09081e500d200d6253854302be047c3108259094a00d2044c059000604841ca802d0316034c29581550ba204b42ff897b02fe022434c82e11dae15b402b84a90a06085a02bc52b0bfe015c011408981220222049c02d2306277400b8fd88123000c02c802d0242034c0aa852b0bfe0e544bd8115025a05fc04286b30ba21924046c5a3053a1644351801709de11ac486408980824524020802d00b2034c09681a502aa458c3cb87ab0eba371c7a983e50b4e02b2042c52b0bfe1acc2e880d30722021436380af121a0fcc2d98459013502162a180ce80c317ec2e7845117d208c4046863902be0dec0498061023901be3c68ab280ab3bf441882da807b0a4c0fc8971035500e67bd89831d1900d622184088007000c0168041006a015401e88550ffa021201ac003007200b4020803500aa384c0ab8f7880ab000c0374039805a01640698155005a016402086930069000e0598003011200b402a8015014a00c400d803902ae003477d91b3012237a201cc00d007102ce0018089005a180c02c838900aa000c01880a5005a010c04480151cf239dc7368e7303c2038400f80de807300b40448603014a000c021805509b246f2001c089005a015400180b3032e26b2001c02d0112015400680b3000603fc01c84a11fe6004423782071bd1000e059800d005a022400180bf0c06015426c91b2816702245d3800380aa00b404480b3018a000c052918c8167397c001c0a5005a022402a80b3016e000c0ab80552366414c0d091c4800702cc01680550112031405b80b3001200b402a8089014a02ec8d991bd007212847f980111bd20f9400b885300063bea05dc0590316032205bc0b3005a015404480a502ae00b43018059050e04cc82991c506160e2c93240b3805a015404480a5016639b407f8e768167016401680550112029430182870266173c7398e791cee38c418587df10f20e2c5d840a5805a0224301852b00b102260658055805a010402a8031008603c4044801b002a394c020802d22c63b648ad8dc701230854250824b0a3211ba044c04101220156016805900820154301852b011202fc0829149014a07bc287916722c63b64315915a814b016402a8089007e010401680bf0c0614ac05940898082452401680550c060164295804101e20d84020914900b200b404b808900820154301852b22ce02948b49163016e3b62059d1671b8e456c1f28352811301048a48059005a0154301852b0112003c020916722d2458c6e3810f015b005c7e5409b8c921ad4252866c8113180c0548451192e08b419f8d2480ab01048a48041221e0224020803500b2040c02a8e5323920bc440c915d22da20bc43f4089805a01041ef803501460714916811304b62c5c2364055805a0cbc0208059005a025c01a80a303ca040c32680f100aa0104887806980821cf43a391e50de202241764055802213ea016c02d1ece00b402c809b015a02cc01880150ba635a43ec86d71ef2030402a8f450612344c0348f74816701647af80b31e8a25e40f9834914f2171c0518f75034a03046b484351ef21e1492588a4816702cc051800f03ca3a34434822b01b902ce3ec87a91e1e033400b8e8c815b026c0168059008202b401880151c263dc46b48417074220242e9805b1ef64b0401e40ad813600b40208e131ebe215420b803d10de3dd407b85fd09b23de204dc02d00df01047a9402d80de007c020806f013600c401680150ba602cc02c92c122a202b46ed8fe1233a466c17a91a2815b00b4020809b00de00543ec80b322a217f426c402d80de026c02c80b3015a00b48d0806f013602cc02c85bd003e) (ReplayFast.packedGroup 6 0x25e404181f10096150c5838149046a0d4405883930b85012e07180c30012018c025809721f1018e04181f100c6138a025c0e30012004430180c312f2003c75f803103de143c8108603018625e4071832f21fa012c1858f3524ca003448b8066809738fc7d583dd1e61002600480e30c0625e402540098186038c3018dad1c860024810854306d243e2004c0e301863cd4301803121ba21ec43b832f21fa002487c90d3050e19341b485d107be0c2c28790fb176243da061c0c301c643ca061c0e30185034e0d985d501a5038e07181368187000486e80c30d2643e2061c06f21f5029e03880a5082e029c40091e7086e1e146d64095812a077a050c0c30f75026658080588123337c02c4089850a04da024c019009101762fe808880b7060409b404f91560162021c00321d1007e0388036802b084421a875f0dca0ed449f4001803600dc00081f31d7e079400f80151d7e36b400a87d91c86017438d841110320d2c90c8f34803f43a400a8bf91b5a01747214001806e3afc000801f008643a4003871b10322024029804f02a2024420b805b21f902467038d071c89014e29080991a32381a027d0e9006238ac04c87351532408c3f590f88087010c7028a1f0142013c6eb90f8809f007c7028043143e028417d8007030609fc51590d2803f00546d64001802a36b40038037003e0f1c7d688bb21d200043ac80530822013c79a40539d7e28d46178007006e276c029805b06924404300809080d7069403540e7800a0a8c42281c90f3e1cec25f815906ce069c11e408585ba180404240678006019a04ac1f105a501b6001816280d722542d3404f80d601b404a8127031e29fc027407f842210e449f80530e5e01fa071c2dd0c06022420a8af10baa06d42f881d717560a12070c9ef116e23ba06fc3c70181031600e80190d4203140b585a9028103760d8889e81b7004c2ea81b50f1214242f840d78032061c11c83930531018e031831b203e011a069cbab0be1033e02c90d0819745348a3851f0132393a064c2fb024604940938143009e09940e440c58246041c08e40c38186436c21c90de818710ec21b90ea8183022c83140658baa019205fc5bb0cf227e205ed0e505821954876855504f901ce7728d4f1d163b5474a8eed01da12f403940b783ca2bc2024c0b7009102ee77c80251d5d02e604e80b913f213f41b840b9916204bc33c40b3804a0122020c0b3015a000c75f803100263b6402080b91dde3a447828d5b1d320f9426082a7018502e605c8e9c8083004c0da864d00620d7402083df092902e618580031d7e004c3ec81b5030e09fc51540b38006007475f4073854e1dea004c00907ca01ca056c0ad015f00c477340ad81663bdc05783bf015902be0578ef0816f439416083a70aaa0b9a059c24f015902be35f80ad9d7e02960018036809700dc3d2804a81430ddc128823a813729c457b9092812700c4127917e812304e486f402f805e232450d408d90660e5c1ad4089826e0c3c11381d703c500ce00180328097012c8354085850a0c64191407999122b1a037c5c907760f0c496406980160034703406792f2386a029d20f00a50186001907a80b300ec02bc00300ab006c01b403b807601360019096807700ec001908a80830e3c06d403b8006010404585fb007642da020c003004e01048518003215607d479484a10e36156446e846f0fe60f245f740418006022c2e782d5000600dc01c8f290116003c6cf83e5009a010485c404d9b3e3ca41b281a30d663e7c252805f01da0694438404194c2092201cc00f0fb100d6001900c805b10ac5fa4027a16e000e0138031005a000c45d8041006a007c20f40358082009c02c802d000600d409a8043009a007c01c809100c10106020802d000622ec8878041004e005402687d90899013600d8026806b00542e98043006204841ca812d135e0f4c4bd817f00361a641708ed70ada2b9c2544027805a000c45d8027223600b400188bb00ae009c02a8069009a015402c802d0006015c01a8121072a1924069852b02aa174409685ff12f605fc34c85a305c20a740378ed680af00b4197802d0006009c45d911b00b200b400188bb004e00d402a809700ae3b3489c80792265015e01a818b00b200b4026809702aa015a01ac027005a000c45d803500aa019c00b832c80cf01540338035005a000c45d802700d344b407e8f4480cf00d402a804d00b200b432480d30a561744359812d0bfe25ec0bf808c80ab009c0168003117603ca01ac02700b2000c0908395005a22ec3268097002e003c014803500aa02e42a0836b0b661aec25289fb014224d4338817b0bee05fc073913680ab00b400188bb004e01346dd8fbd227244cc7a2810f2235013601680031176009c89b4035805a000c45d802700823cf48848fb51b6e0f9488982a90b3100a6007809702420e54096832f12f604540bf8084804f00d40138029011200b402685ff00aa019c77340558bce263c0068f78809b022401a8027005200b400188bb00820b7c0208003005a00e445d80670bf6015201cc04d0071019e0168ef302963bea01ac0270112019c01a806880cf01040148f4d009a3b5201ac04122b63d4c00685c8804f00a402c8003024200b43268097006a17fc9798541192a27ec1ec845d01421c5437486df05f619ac01388f311f1)))) (q (q (ReplayFast.packedGroup 6 0x2fe0398fbc8163010409b409f803201f604f807d21f1027e04b806d00123eb2036c03100d63f54197806d1f5a042401880731f6e01047ef406d890a01b2044c06b0112027c0588039233d02c604b8ff0813f3e8400180131f5d022604481090c0e022c044c00300263eb203bc32f21f901ae1fa8073013e01ac7df80391f8101ae04f808900ee01ac1fa89b31fde00e41278ffc813f02242c280e28113263403bc07700d7038c1fa8073005600e47d1403d80720074001803d001a3cd201ec731000643f4021803d00d63afc00180730062432c86e90d302e210dc38d80d11b5901ae00b8039807200f60128084807300e404480bf0112000c86980390112027c0588003007a43f406c800d0612000c0b88aad14563eb46d681e504fe0f94035818281b30224047c0031e6900f6001864d00622a9c2a285f9084e2b8425284e70e22163c37482fb064a023c00587d9001a00f4703408f8bf2023c69240b1800600c4058824f21b902c6001805f00d1022604f8137016241a401b80891f3e0a8c96f8731217502c602c9060813f027c039907a813f00e404f80b1017f093c02f40b180061cc487e409f800600e403986c12196017e32680310126017c31084990a76203c35d84e680bf06d40098031094a017c3348b9c812706d4049404580e60114891409386ba068c2818650808b428c0128043049e468c8a880430083004c3ec89b2807300e40018041008a00648744045807201040018045003202aa022c0390082000c0228019204101160208019008a024c01c804100e2000c303873121fa149479a800d18b20cc42ac868907f21b343ff83b3086608fc0a98218812700e403bc0031f59011601c80030062437400c80418072000c3268073006201dc04f804121d2412c7718fd5222e024c1278145061a004c05980451b9e03ec0588f5c8083027c3268077007201cc01880d9049e004c05982eb0082038c05f9121205a1f6416c40bf802600c4071807305d6011406f80bf206d037e32680fb0062038406f40e380623f5a070c031028a24540768dd081bf3c340778f6481b3027c01c80310197000c86e409f8072000c04f80cb0156193400980b30fb205a402040cb8c9a01dc01c800300e643a4765904b1f72093c0a28013016601148958db901f6442c7a0830b016303b448a409f8072000c04f8263008202c4874904b060e030e00980bf8fb21fba058c64d0162004c3ec8168816310dc0019021060e0f6c7d6876f0e8643f4213800d1e71027e01c8003013e02c40129018816302cc81c409f8c9a01dc01c800300e6027c874824f002602cc0228dc501f601047e491591e9e03b40a292c6813f00e404f824f002602cc3ec8041110a14948b4409f8072000c75f80251e6200341ed4039806e0064834900d013e00e40488f9e813f01cc04f40ab80e6432a04fc06120bd02263e980390e8d021609b826300b241a203ec0031f4501ce000800300e6022c2fe80d880e700c4033c04d0001017600180f48013000c04540018002019c03980bf00122334016400980ce01cc05f81f100020b74004805d008e088c03e407380ce00040eb80090002019c16e818916aa0d34023831b05310026000806705ba20cc0048073010a011c1118c12810b25dc033405d80ba0002039c3a503f5002604f800100ce0b7441980bf03e2011c04481d903e617f42e585c7010a0094009801d004202ac00481b5030e3aec14e837f0d4201cc05880b58cd20302039c0b5030e09fc0dd80cb0f9620ec5e3807301860f946e3407381c22b7c03940cb87c61f2c41d8bc715be030e0659144818327e494085f0817f019c000818503360772058c49911a61882055c0190001029e15a82c5008d027e324800100ce0b740da8651013e104c04ac47f0c8d01f65788c13058e014a03bc88d0bda1272033c1370001014e01681b50baa027494080bf150900fe2dd8678805b034c5d5928113f100060008053006d0006029803f005a01dc00083c700ce00248749061018217f42e78705192e08b487e801705f6147c7c984bb189a1d34917906f13ce1bf414e86a70d3e23d427f84e080a7014c03b800100de01f2029c05321ed01f602990f90002002487484971b5a055487d4053801243a400090f90692014c75f8437007e0c5c11a8293014e1f642128d3080a743e42fe803f00ee08b404a8293002e1f64055403fa04201dc00490e9007e01f487e90692436014a01fc00921d201dc87c906900fa43f490d80010fb200fc061407d8162002400080770fb2003c874807d1d7d030e0088ebf04663eb2058c07700120a24874402da1f2009487c864f00020f1c0168565018100b6058807700020024874900d0a42184c75f83a921fa1d1c43b80df0bfa173c64b822d05f61b4437e802d0c7102c687c8025103502ae00490e900021c1487e851f0c4e3eb2000c00121b9020e87b87e3204100060008077a1e6019e033806980624372033c06701ca43e2033d0f700ce43e43268031001243a40608f35001a05a475f800f1b5a0f940558e43137a2d3c14a825680cf43e403390f720420024874807700d20a6c52a90fc80ef00248748025243626f487e827f00ee2014404921318b214d4798406780620302031c2590245002607180c30062002406080c30012012e04b90b6801300240618603001e) (q (ReplayFast.packedGroup 6 0x19c88d403180ce446c018918b004a4522018c00321ba462c9348041231d00b692e8026803f004c007802b21d200dc009802d003e033a016c01300ce432483180a3038a2b4c17d8309060e43f480d854700c62502015c00f0149007e03d90f8803304dc0da801d033e0adc1638b9d052a22b45784015817a04da008c0071b5900260128136800b00140048011006e000c00a4011802200cc02c4011802200248344011801200540024009801204dc008800513da01cc8b291350082470a008c0050c9a0e7c01e40098cb6011415c82af0012021403a819d002209bc1ad80c48023161c0424009826e002400c80ba801301c40598009000a007432d82e3009206bc19f80110a1a0e7c0e8401180120b8c02282b9000a176c039839d04420cd402d85f907e1002602282b9055e0a34023804905220192002c01100120b9c66c8043000a007c87c40058022002466c80050522022a004c01f000a0024015801321a500ae015804b003e00140048dc91b5604dc578801903ca1f6449f8d4c8057007c002800921a600141f2804b001204dc578801903ca458c3af8ed8803f0014004803100750046002808b00560094008801e8057000c00880050012434a008c031005604dc008803f0ca6013c4fc880f005a140c24c404f8ca60d0c35b85c4805b004c4fc805307e5004609b828f00220d7436a8092802304dc0088af1005604dc0da8073005a00741678187072a133a008c137036a1754018808d072a2bc40c380c10022191c06d404b800a0024039910e805701240254005809e00ac02280050055013e015804f0092001600e800500624522027c02b026e00c402780db150a2bc2027c02b00a204dc02982ef009e0e5400e82ce809f00ac028813700a600fc008804e80a706d42ea83ed13f1013e0158b9d026d00463268031052a19a40538011093100fe09b81b50baa014c06e818305d20274027803f0c8d0146015804b855e012c09b404f813a02542fa404b8baa00c400981b5004a02e2022c2e719b2010e3eb8136805700c402e80688047000c86980131b8d005687c864d07be00f2008c5ad0c6d002600480230156001400a80110fb100560028023008a0054021802b085228bc258804a808700446d7402b802e3afa00ac02321d200c40198ebf002a010c1d98176802b008c75f8073005600343ec8f370146079400a404b94ea43f2022c00700461c6c3ff80331d7e0e6487b4043a1d2028441c4033802e0012011c01d000b098c0398005026e00cc01181b515e2103c0dc8b1703ee1c8c1ad8c13033e08bc06b4023800a008c0358039000a04dc0da8af1030e011432b8042808b001400987d900e601143268137036a061c13f874710761efc14e8027227d01160028137036a061c13f8af10baa004c3ec92b3008a014c41d829d1826186c069809c808b001400c8efb00e644dc002813715e2079400987d913661fbc49f861f00be471a021c1b50baa00c44f68053018219a435d849b093214e42734039854e04dc2ea81b5030e09fc13487cd23ce1edc01c40338066001400987ca80730a9c08b4033800a04dc0da807315e2061c58b827f25e221b441d4029836a01440c340279826200c578402380e600c488d8023004e150c0188005002600a43ec806b065e26cc01c80331bb100e601480c30009009e018800500261f6401390410052012c002403381923d92011c027004600c472f8039000a0064019806b0fb2010c0578045000a00a401887d90e06488c03f9043009702dc3ed4045800a006401887d90e06488c02580451ec201fc745404b9ba601fc6a74045800a00a400c806b008a02dc556404580620c24064850f0a8a2f9c8c984391ddd010e01891791dc6373c4f98a31145e412c8bf854501923d72019c0330073004c0024033807201cc018911d000a1f643038029049e26cc0214029826e0012011c031212e079c0058023000a093c013806b006200a40c3818504fe079401985c7003202b405a893f0fb625d457080d48067008c0028657256500a60da8004804f01cc0a7402380e6053c00280b10062463a002c06b000a008c0138033000601cc0189075006e427c027813f0152150c803844b0121009e0118005000601cc025802a804741a403990cb0046001403b8e430612002c3f740238046003c01b8023000a0cbc87e81710155008e002806900d600c46d68027004643e403990cb065e43f41f28309040643ec0188028804f001403480730056025c8364005804e00140344027800600140188037001e06b4002802700d602640018031213600e409f40438062465c01c9192804f00140398031219200c4039800320e900160358027008601cc0028da9001e01140078ebf01d243a2022d0e91d7e10dc039871b0ffe0b9422290cc8087009c0398060804f010c01380030072022a021d0f921d201ac3268039008a19348748a11086a1f640078ebf018e246410884f524be285c44081d5010243f417d81430a8a0492002c043000a00e400480070c9a011607590f6800b01ac002801f800643e2002d0f900e6018400f8c41187e3cac151800510760244073404380864294022808a80d701ac7f0809f1d2e022403e87d9017e01b438d87ff01a20e6451786bf1afd0346044807d0fb201b409b80bf136635e41f287dd096229d47fe80971ff5) (ReplayFast.packedGroup 4 0xc855401787ca005c43180010006092401b401780020f94013814d006a12840168001000600dc00b8f06805b0004001808b0bfa00dc11684bb0de601e4935821b0135009e0008003011600dc08684d6803f41ec013907b226a0094016800b003e00c400e8019005e3c241a98fc2805f41ec89a81b5030e09fc0128019005e00c4016800b003e13dc2508f3d11463d22017c02f006600746ba4033803e00bc018802d0016218c2508d62806341ec89a8025005e00b400583e307ca315400e81b51b6e16046ba80391b8100be83d8013004d00b60108055004f000c865401f800a44b200ac52b21f5002e0058137009a4372005c03b0016009c7068005004e000c0058e4100261f6469a80151cc63974019801d005a04ac70e400b800a00f40059147004a4612005c01f0016021a00fc00b007a3d32005c03b003e105c25080cb0016009c00980091baa00142558013002a43942ea81b5003a027407c8261005e0f8c0c6401f8196002c01e80330062007c6e79145002a45f400e802d02563f5201ec263007700148a4918100064374033918b0026374400c8f5f231a293c00e8fd6804f000c86e8033002606d400e8af1030e09fc01d8f5f0fb21d1c38d87bf0fa62064013829d0e460ba4134918d06b6128415c901d1f8d00ee00291808067))) (q (ReplayFast.packedGroup 3 0xac87e800f014636b400a800b0fd643dc0088ebf07d6020a008c027000643e400390e9001a00ac87e800f014636b400a8016801f000c0f280111d7e006c0058015001e36b200ac00521e6125c1f290f700de1f741af90fa8023000400180cd00161fac49f90f6801b003404740078002009c00190f9002a00b40038011004a05c4011402d800643e4015c0250002000c4d990d2802b009c00190f921fa303c2ff8003002a174c0058005000601bc8794027800a42ac01b8017006e34a4124401f8396000200bc01b0015000600f8017004e00040018d9e804f00ac0004017803e000400b80570015005e00280170002) (q (ReplayFast.packedGroup 2 0xa7400e80050002004c3ec87470e361f4c40c87f3002234a46be820117e22fcc7e783e5084a122c23783c51366001c2764011800a46c2004c2bf0012001400591b11a523fc2007c02100050036013800315e2304c10281e500261f645498000800f47e40004003800a0004013800321f2001c874800d21e6) (ReplayFast.packedGroup 1 0x4e000c006800f001600240008005053a001c8ad80130fb200a2003c00b053a004c3ec806f0052459c00f80188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37421 : (runProg 6 (evenMask 217) (s37421,get4 s37421 0) p37421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [63] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s37421 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3663,(R Z7398 u18 18),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1146 u118 118),Z5291,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1899,Z6298,Z1899,Z1899⟩,⟨(R u113 Z2725 113),(R Z6898 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3877,(R Z7510 u18 18),(R (R Z326 u3 3) u5 5)⟩,⟨Z1310,Z5649,Z1310,Z1310⟩,⟨(R u112 Z2074 112),(R (R Z6476 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7034 u58 58),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4882,Z7629,(R Z617 u74 74)⟩,⟨Z1479,Z5857,Z1479,Z1479⟩,⟨(R u112 Z2275 112),(R (R Z6675 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3223,Z7168,Z3223,Z3223⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5142,(R (R Z7777 u54 54) u118 118),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1605 96),(R Z6114 u18 18),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z6779 u18 18),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R (R Z7291 u58 58) u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3719,(R (R Z7418 u54 54) u118 118),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1181,Z5407,Z1181,Z1181⟩,⟨Z1959,(R Z6338 u58 58),Z1959,Z1959⟩,⟨Z2822,Z6925,Z2822,Z2822⟩⟩,⟨⟨Z374,Z4754,(R Z7539 u18 18),Z374⟩,⟨Z1371,Z5696,Z1371,Z1371⟩,⟨(R u34 Z2145 34),(R (R Z6513 u54 54) u118 118),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3048,(R Z7079 u58 58),Z3048,Z3048⟩⟩,⟨⟨(R Z668 u69 69),Z4971,Z7659,(R Z668 u69 69)⟩,⟨Z1506,Z5960,Z1506,Z1506⟩,⟨Z2313,(R Z6704 u58 58),Z2313,Z2313⟩,⟨Z3261,(R (R Z7204 u18 18) u74 74),Z3261,Z3261⟩⟩,⟨⟨Z980,Z5185,(R (R Z7810 u54 54) u118 118),Z980⟩,⟨(R u96 Z1651 96),Z6156,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R Z6802 u18 18),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R Z7316 u18 18),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3821,(R (R Z7456 u54 54) u118 118),(R u67 Z174 67)⟩,⟨(R u32 Z1209 32),Z5526,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,(R (R Z6391 u18 18) u58 58),Z2004,Z2004⟩,⟨(R (R Z2866 u52 52) u54 54),Z6962,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z475,Z4780,(R (R Z7564 u18 18) u58 58),Z475⟩,⟨Z1401,Z5733,Z1401,Z1401⟩,⟨Z2209,(R (R Z6582 u54 54) u118 118),Z2209,Z2209⟩,⟨Z3105,Z7103,Z3105,Z3105⟩⟩,⟨⟨(R Z723 u74 74),Z5060,(R Z7686 u58 58),(R Z723 u74 74)⟩,⟨(R u32 Z1523 32),Z6014,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z6729,Z2338,Z2338⟩,⟨Z3323,(R Z7230 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z1029,Z5232,(R (R (R Z7846 u54 54) u58 58) u118 118),Z1029⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z6202 u74 74),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2484 112),Z6827,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,(R Z7340 u58 58),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z288,Z3857,(R Z7490 u18 18),Z288⟩,⟨(R u96 Z1247 96),Z5563,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6436,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,(R Z7006 u58 58),Z2978,Z2978⟩⟩,⟨⟨(R u67 Z555 67),Z4825,(R Z7602 u58 58),(R u67 Z555 67)⟩,⟨(R u32 Z1426 32),Z5823,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,Z6616,Z2237,Z2237⟩,⟨Z3153,Z7127,Z3153,Z3153⟩⟩,⟨⟨Z766,Z5097,Z7716,Z766⟩,⟨Z1572,Z6073,Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R (R Z6750 u18 18) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,(R Z7261 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5261,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1812 u97 97),Z6252,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2617 113),Z6862,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,(R (R Z7372 u54 54) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3670,(R Z7403 u18 18),(R u1 Z40 1)⟩,⟨Z1154,Z5304,Z1154,Z1154⟩,⟨(R (R Z1919 u69 69) u97 97),Z6306,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2795,(R Z6905 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z335,Z3881,(R Z7515 u18 18),Z335⟩,⟨(R (R Z1333 u18 18) u58 58),Z5661,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6484 u58 58),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3029,(R Z7042 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z628,Z4905,Z7634,Z628⟩,⟨Z1484,Z5867,Z1484,Z1484⟩,⟨(R u112 Z2285 112),(R (R Z6681 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,(R Z7176 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5146,(R (R Z7787 u54 54) u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z6124,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R Z6788 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R (R Z7302 u54 54) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z153,Z3735,Z7422,Z153⟩,⟨Z1188,Z5425,Z1188,Z1188⟩,⟨(R (R Z1976 u98 98) u118 118),Z6348,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2831,(R Z6932 u18 18),Z2831,Z2831⟩⟩,⟨⟨Z379,Z4762,(R Z7545 u18 18),Z379⟩,⟨Z1380,Z5703,Z1380,Z1380⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6521 u58 58),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3052,(R Z7086 u18 18),Z3052,Z3052⟩⟩,⟨⟨Z676,Z5001,Z7665,Z676⟩,⟨Z1510,Z5968,Z1510,Z1510⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7210 u18 18) u54 54) u74 74) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z997,Z5196,Z7814,Z997⟩,⟨(R u96 Z1655 96),Z6166,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6806,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z186,Z3825,Z7460,Z186⟩,⟨(R u32 Z1218 32),Z5536,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z6404,Z2015,Z2015⟩,⟨(R u113 Z2921 113),(R (R Z6977 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4792,Z7569,(R Z483 u9 9)⟩,⟨Z1405,Z5743,Z1405,Z1405⟩,⟨Z2217,(R Z6590 u58 58),Z2217,Z2217⟩,⟨Z3121,Z7107,Z3121,Z3121⟩⟩,⟨⟨Z737,Z5064,(R (R Z7700 u54 54) u118 118),Z737⟩,⟨(R u32 Z1534 32),Z6030,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,Z6735,Z2342,Z2342⟩,⟨Z3327,(R Z7236 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z1036,Z5247,Z1036,Z1036⟩,⟨Z1770,(R (R Z6222 u58 58) u74 74),Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6835,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3536,Z7345,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3861,(R (R (R Z7496 u18 18) u54 54) u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5574,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6444,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,Z7012,Z2988,Z2988⟩⟩,⟨⟨(R Z561 u73 73),Z4853,(R (R Z7607 u54 54) u118 118),(R Z561 u73 73)⟩,⟨(R u96 Z1440 96),Z5827,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,Z6626,Z2241,Z2241⟩,⟨Z3157,Z7141,Z3157,Z3157⟩⟩,⟨⟨Z774,Z5109,(R (R Z7726 u54 54) u118 118),Z774⟩,⟨(R u32 Z1576 32),(R (R Z6082 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3390,(R Z7268 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z1103,Z5265,Z1103,Z1103⟩,⟨(R u34 Z1833 34),Z6268,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 Z2672 116),(R (R Z6876 u54 54) u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3617,(R (R Z7378 u54 54) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3699,(R (R Z7408 u18 18) u58 58),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1164,Z5312,Z1164,Z1164⟩,⟨Z1924,Z6318,Z1924,Z1924⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6910 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z346,Z3886,(R Z7520 u18 18),Z346⟩,⟨Z1342,Z5682,Z1342,Z1342⟩,⟨Z2110,Z6492,Z2110,Z2110⟩,⟨Z3037,(R Z7052 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4921,Z7639,(R (R Z643 u5 5) u9 9)⟩,⟨Z1497,Z5883,Z1497,Z1497⟩,⟨Z2300,(R (R Z6686 u54 54) u118 118),Z2300,Z2300⟩,⟨Z3251,(R Z7184 u74 74),Z3251,Z3251⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5157,Z7792,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z6136,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z6792,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3445,Z7306,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z159,Z3758,Z7430,Z159⟩,⟨Z1194,Z5473,Z1194,Z1194⟩,⟨Z1987,(R Z6366 u18 18),Z1987,Z1987⟩,⟨Z2835,(R (R Z6941 u54 54) u118 118),Z2835,Z2835⟩⟩,⟨⟨Z391,Z4771,(R Z7550 u18 18),Z391⟩,⟨Z1389,Z5707,Z1389,Z1389⟩,⟨Z2189,Z6526,Z2189,Z2189⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7091 u18 18),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z680,Z5007,Z7671,Z680⟩,⟨Z1514,Z5982,Z1514,Z1514⟩,⟨Z2328,Z6718,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7216 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1016,Z5213,(R (R (R Z7824 u54 54) u58 58) u118 118),Z1016⟩,⟨(R u34 Z1723 34),(R Z6176 u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2476 112),(R Z6815 u58 58),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3509,Z7330,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z261,Z3829,(R (R (R Z7480 u54 54) u58 58) u118 118),Z261⟩,⟨(R u96 Z1232 96),Z5540,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z6416,Z2019,Z2019⟩,⟨(R u113 Z2930 113),Z6984,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4807,Z7579,Z519⟩,⟨Z1410,Z5749,Z1410,Z1410⟩,⟨Z2226,Z6596,Z2226,Z2226⟩,⟨(R (R Z3131 u53 53) u57 57),Z7116,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z741,Z5068,(R (R Z7707 u54 54) u118 118),Z741⟩,⟨(R u96 Z1548 96),Z6040,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,Z6740,Z2346,Z2346⟩,⟨Z3335,(R Z7241 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5253,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6231 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6851 u54 54) u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3559,Z7351,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z300,Z3866,(R Z7500 u18 18),Z300⟩,⟨Z1284,Z5579,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6450,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u114 114),Z7021,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z586,Z4861,Z7611,Z586⟩,⟨(R u96 Z1450 96),Z5831,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z6640,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R Z7147 u54 54) u118 118),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5127,(R Z7730 u58 58),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1581 32),Z6094,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z6763 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R (R (R Z7273 u54 54) u74 74) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z1126,Z5271,Z1126,Z1126⟩,⟨(R u116 Z1863 116),(R Z6281 u58 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6881 u58 58),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3632,(R (R (R Z7389 u54 54) u58 58) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3706,Z7412,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1173,Z5368,Z1173,Z1173⟩,⟨Z1933,(R (R Z6330 u54 54) u118 118),Z1933,Z1933⟩,⟨Z2816,(R Z6916 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z356,Z4743,(R Z7535 u18 18),Z356⟩,⟨(R Z1356 u74 74),Z5686,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6505,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3044,Z7067,Z3044,Z3044⟩⟩,⟨⟨Z654,Z4945,Z7653,Z654⟩,⟨Z1501,Z5951,Z1501,Z1501⟩,⟨Z2308,Z6696,Z2308,Z2308⟩,⟨Z3257,(R Z7198 u74 74),Z3257,Z3257⟩⟩,⟨⟨Z967,Z5173,Z7796,Z967⟩,⟨(R u96 Z1647 96),Z6144,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),(R Z6797 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,(R Z7311 u18 18),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3762,(R (R Z7439 u54 54) u118 118),(R Z163 u3 3)⟩,⟨Z1198,Z5505,Z1198,Z1198⟩,⟨Z1993,(R (R (R Z6382 u18 18) u54 54) u118 118),Z1993,Z1993⟩,⟨Z2839,(R Z6947 u18 18),Z2839,Z2839⟩⟩,⟨⟨Z404,Z4775,(R (R (R Z7559 u18 18) u54 54) u118 118),Z404⟩,⟨Z1397,Z5727,Z1397,Z1397⟩,⟨Z2203,Z6570,Z2203,Z2203⟩,⟨(R u116 Z3087 116),Z7096,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z697,Z5053,(R (R Z7681 u54 54) u118 118),Z697⟩,⟨Z1518,Z5998,Z1518,Z1518⟩,⟨Z2333,Z6724,Z2333,Z2333⟩,⟨Z3319,(R Z7225 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u116 Z1024 116),Z5227,Z7832,(R u116 Z1024 116)⟩,⟨(R u34 Z1727 34),(R Z6186 u74 74),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2480 112),Z6821,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,Z7335,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3852,Z7484,(R Z268 u5 5)⟩,⟨(R u96 Z1241 96),Z5558,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2026,Z6424,Z2026,Z2026⟩,⟨(R u113 Z2937 113),Z6990,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4821,Z7587,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5810,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z6604,Z2230,Z2230⟩,⟨Z3146,(R (R Z7123 u54 54) u118 118),Z3146,Z3146⟩⟩,⟨⟨Z748,Z5072,Z7711,Z748⟩,⟨(R u96 Z1558 96),Z6054,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6746,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7246 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z1072,Z5257,Z1072,Z1072⟩,⟨Z1808,Z6244,Z1808,Z1808⟩,⟨(R u113 Z2613 113),Z6855,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,Z7366,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z320,Z3872,(R Z7505 u18 18),Z320⟩,⟨(R (R Z1304 u73 73) u81 81),Z5585,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z6464,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,(R (R Z7030 u54 54) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z612 u74 74),Z4875,(R (R (R Z7624 u54 54) u58 58) u118 118),(R Z612 u74 74)⟩,⟨(R u96 Z1458 96),Z5837,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z6648,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u118 118),(R (R (R Z7164 u54 54) u58 58) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5137,Z7772,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1601 96),(R Z6104 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R (R Z6774 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3417,(R (R (R Z7285 u54 54) u74 74) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z1138,Z5286,Z1138,Z1138⟩,⟨(R (R Z1893 u5 5) u33 33),Z6288,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2718 113),Z6892,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3645,Z7393,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7399 u18 18),(R u1 Z36 1)⟩,⟨(R Z1147 u118 118),Z5293,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1905,Z6300,Z1905,Z1905⟩,⟨(R u113 Z2726 113),(R Z6901 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u67 Z331 67),Z3878,(R Z7511 u18 18),(R u67 Z331 67)⟩,⟨Z1313,Z5654,Z1313,Z1313⟩,⟨(R u112 Z2076 112),Z6478,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7035 u58 58),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4900,(R Z7630 u58 58),Z618⟩,⟨Z1480,Z5859,Z1480,Z1480⟩,⟨(R u112 Z2279 112),(R (R Z6676 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3224,(R Z7170 u58 58),Z3224,Z3224⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5143,Z7778,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1606 96),Z6118,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6780,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R Z7292 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3721,Z7419,(R u67 Z139 67)⟩,⟨Z1185,Z5414,Z1185,Z1185⟩,⟨(R (R Z1971 u98 98) u118 118),Z6342,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2823,(R (R Z6927 u54 54) u118 118),Z2823,Z2823⟩⟩,⟨⟨Z375,Z4757,(R (R (R Z7541 u18 18) u54 54) u118 118),Z375⟩,⟨Z1374,Z5697,Z1374,Z1374⟩,⟨(R Z2159 u58 58),(R (R Z6514 u54 54) u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3049,(R Z7082 u18 18),Z3049,Z3049⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4978,(R (R Z7662 u54 54) u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨Z1507,(R Z5962 u74 74),Z1507,Z1507⟩,⟨Z2314,(R Z6706 u58 58),Z2314,Z2314⟩,⟨Z3262,(R (R Z7206 u18 18) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R Z984 u81 81),Z5186,(R (R Z7811 u54 54) u118 118),(R Z984 u81 81)⟩,⟨(R u96 Z1652 96),(R Z6158 u58 58),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R (R Z6803 u18 18) u58 58),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3467,(R (R Z7317 u18 18) u58 58),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3822,Z7457,(R u67 Z176 67)⟩,⟨(R u32 Z1210 32),Z5529,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,(R Z6394 u18 18),Z2007,Z2007⟩,⟨(R u116 Z2872 116),(R (R Z6966 u54 54) u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z478,Z4781,(R (R Z7565 u18 18) u58 58),Z478⟩,⟨Z1402,Z5738,Z1402,Z1402⟩,⟨Z2212,(R (R Z6584 u54 54) u118 118),Z2212,Z2212⟩,⟨Z3108,(R Z7104 u58 58),Z3108,Z3108⟩⟩,⟨⟨Z724,Z5061,Z7687,Z724⟩,⟨(R u32 Z1531 32),Z6016,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,Z6730,Z2339,Z2339⟩,⟨Z3324,(R Z7231 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u116 Z1030 116),Z5233,(R (R (R Z7847 u54 54) u58 58) u118 118),(R u116 Z1030 116)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6206 u74 74),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2485 112),Z6828,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3527,Z7341,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z289,Z3858,(R Z7492 u18 18),Z289⟩,⟨Z1254,Z5564,Z1254,Z1254⟩,⟨(R u48 Z2035 48),(R Z6438 u58 58),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2979,Z7007,Z2979,Z2979⟩⟩,⟨⟨(R u67 Z556 67),Z4843,Z7603,(R u67 Z556 67)⟩,⟨(R u32 Z1430 32),Z5824,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,(R Z6618 u58 58),Z2238,Z2238⟩,⟨Z3154,Z7137,Z3154,Z3154⟩⟩,⟨⟨Z771,Z5104,(R (R Z7723 u54 54) u118 118),Z771⟩,⟨(R u32 Z1573 32),Z6074,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R Z6752 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,(R (R Z7262 u58 58) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5262,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1818,Z6258,Z1818,Z1818⟩,⟨(R u116 Z2660 116),(R (R Z6864 u54 54) u118 118),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3614,(R Z7374 u58 58),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3680,(R Z7404 u18 18),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1159,Z5305,Z1159,Z1159⟩,⟨(R (R Z1920 u69 69) u97 97),Z6308,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2796,(R Z6906 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u67 Z343 67),Z3883,(R (R (R Z7517 u18 18) u54 54) u118 118),(R u67 Z343 67)⟩,⟨Z1335,Z5671,Z1335,Z1335⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6486,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R Z7044 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z634,Z4910,Z7635,Z634⟩,⟨Z1485,Z5870,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R (R Z6682 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,(R Z7177 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z936,Z5147,(R (R (R Z7788 u54 54) u58 58) u118 118),Z936⟩,⟨(R u32 Z1629 32),Z6126,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z6789,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,Z7303,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z154,Z3739,Z7423,Z154⟩,⟨Z1189,Z5453,Z1189,Z1189⟩,⟨Z1977,(R Z6350 u18 18),Z1977,Z1977⟩,⟨Z2832,Z6933,Z2832,Z2832⟩⟩,⟨⟨Z380,Z4763,(R (R (R Z7547 u18 18) u54 54) u118 118),Z380⟩,⟨Z1383,Z5704,Z1383,Z1383⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6522 u58 58),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z3074 u52 52) u58 58),(R Z7087 u18 18),(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z677,Z5003,Z7666,Z677⟩,⟨Z1511,Z5970,Z1511,Z1511⟩,⟨Z2320,(R Z6714 u74 74),Z2320,Z2320⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7212 u18 18) u58 58) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5197,(R Z7815 u58 58),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u96 Z1656 96),Z6168,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6807,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,Z7321,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z187,Z3826,(R (R Z7463 u54 54) u118 118),Z187⟩,⟨(R u32 Z1219 32),Z5537,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6406,Z2016,Z2016⟩,⟨(R u113 Z2924 113),(R Z6979 u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4799,(R (R Z7573 u54 54) u118 118),(R Z484 u9 9)⟩,⟨Z1407,Z5744,Z1407,Z1407⟩,⟨Z2218,(R Z6592 u58 58),Z2218,Z2218⟩,⟨(R (R Z3127 u53 53) u57 57),Z7110,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z738,Z5065,Z7701,Z738⟩,⟨(R u32 Z1535 32),Z6032,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,Z6736,Z2343,Z2343⟩,⟨Z3328,(R Z7237 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1042,Z5248,Z1042,Z1042⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6226 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2515 113),Z6837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,(R (R Z7348 u54 54) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3862,(R Z7497 u18 18),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5575,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6445,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2991,(R Z7013 u58 58),Z2991,Z2991⟩⟩,⟨⟨Z565,Z4854,Z7608,Z565⟩,⟨(R u96 Z1444 96),Z5828,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6627,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7142 u58 58),Z3158,Z3158⟩⟩,⟨⟨Z775,Z5110,(R Z7727 u58 58),Z775⟩,⟨(R u32 Z1578 32),(R (R Z6084 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z6760 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,(R (R Z7269 u58 58) u74 74),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5266,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u116 Z1850 116),(R (R Z6274 u54 54) u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2673 116),(R (R Z6877 u54 54) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3618,Z7379,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3701,(R Z7409 u18 18),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1165,Z5332,Z1165,Z1165⟩,⟨Z1928,Z6320,Z1928,Z1928⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6912 u54 54) u74 74) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z350 u69 69),Z4733,(R Z7521 u18 18),(R Z350 u69 69)⟩,⟨Z1348,Z5683,Z1348,Z1348⟩,⟨Z2121,Z6498,Z2121,Z2121⟩,⟨Z3041,(R Z7054 u18 18),Z3041,Z3041⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4923,Z7641,(R (R Z644 u5 5) u9 9)⟩,⟨Z1498,(R Z5887 u74 74),Z1498,Z1498⟩,⟨Z2301,(R (R Z6688 u54 54) u118 118),Z2301,Z2301⟩,⟨Z3252,(R (R Z7185 u58 58) u74 74),Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5159,Z7793,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z6138,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R Z6793 u18 18),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3446,(R Z7307 u18 18),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z160,Z3759,(R Z7431 u58 58),Z160⟩,⟨Z1195,Z5480,Z1195,Z1195⟩,⟨Z1988,(R Z6368 u18 18),Z1988,Z1988⟩,⟨Z2836,Z6942,Z2836,Z2836⟩⟩,⟨⟨Z392,Z4772,(R Z7551 u18 18),Z392⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨Z2191,Z6528,Z2191,Z2191⟩,⟨(R u116 Z3080 116),(R (R Z7092 u18 18) u58 58),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z689,Z5014,(R (R Z7678 u54 54) u118 118),Z689⟩,⟨Z1515,Z5986,Z1515,Z1515⟩,⟨Z2329,Z6720,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7218 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1017,Z5217,(R (R Z7825 u54 54) u118 118),Z1017⟩,⟨(R u50 (R u34 Z1724 34) 50),(R (R Z6178 u18 18) u74 74),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2477 112),Z6816,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,Z7331,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z262,Z3830,(R (R Z7481 u54 54) u118 118),Z262⟩,⟨(R u96 Z1235 96),Z5541,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z6418,Z2020,Z2020⟩,⟨(R u113 Z2933 113),(R (R Z6987 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,Z4816,(R (R Z7583 u54 54) u118 118),Z522⟩,⟨Z1411,Z5760,Z1411,Z1411⟩,⟨Z2227,Z6598,Z2227,Z2227⟩,⟨Z3133,Z7117,Z3133,Z3133⟩⟩,⟨⟨Z742,Z5069,Z7708,Z742⟩,⟨(R u96 Z1549 96),Z6042,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,(R (R Z6743 u54 54) u118 118),Z2347,Z2347⟩,⟨Z3337,(R (R (R Z7243 u54 54) u74 74) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5254,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1796,Z6234,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6852,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3560,Z7352,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z308,Z3868,(R Z7501 u18 18),Z308⟩,⟨Z1287,Z5580,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z6452,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2998 u114 114),(R (R Z7027 u54 54) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z588,Z4862,(R (R Z7613 u54 54) u118 118),Z588⟩,⟨(R u96 Z1451 96),Z5833,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z6642 u58 58),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,(R (R Z7153 u54 54) u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5129,Z7732,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1582 32),Z6098,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R Z6765 u18 18),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,(R Z7277 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z1127,Z5272,Z1127,Z1127⟩,⟨(R Z1866 u98 98),(R Z6283 u58 58),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6882 u58 58),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3641,(R (R Z7390 u54 54) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3708,Z7414,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1175,Z5375,Z1175,Z1175⟩,⟨(R u34 Z1937 34),(R (R Z6332 u54 54) u118 118),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2817,Z6919,Z2817,Z2817⟩⟩,⟨⟨Z359,Z4744,(R (R Z7536 u18 18) u58 58),Z359⟩,⟨(R Z1359 u74 74),Z5693,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6506,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3045,(R Z7068 u18 18),Z3045,Z3045⟩⟩,⟨⟨Z660,Z4957,(R (R Z7655 u54 54) u118 118),Z660⟩,⟨Z1503,Z5954,Z1503,Z1503⟩,⟨Z2310,Z6700,Z2310,Z2310⟩,⟨Z3258,(R Z7201 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u67 Z968 67),Z5178,(R (R Z7798 u54 54) u118 118),(R u67 Z968 67)⟩,⟨(R u96 Z1648 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z6798 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,(R Z7312 u18 18),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3763,Z7440,(R Z164 u3 3)⟩,⟨Z1199,Z5513,Z1199,Z1199⟩,⟨Z1996,(R (R (R Z6384 u18 18) u54 54) u118 118),Z1996,Z1996⟩,⟨Z2840,(R Z6950 u18 18),Z2840,Z2840⟩⟩,⟨⟨Z405,Z4776,(R (R (R Z7560 u18 18) u54 54) u118 118),Z405⟩,⟨Z1398,Z5728,Z1398,Z1398⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,⟨(R u116 Z3092 116),Z7098,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z706,Z5056,(R Z7682 u58 58),Z706⟩,⟨(R u32 Z1520 32),Z6002,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R (R Z6726 u54 54) u118 118),Z2334,Z2334⟩,⟨Z3320,(R Z7226 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u116 Z1025 116),Z5229,(R (R (R Z7843 u54 54) u58 58) u118 118),(R u116 Z1025 116)⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6188 u74 74),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2481 112),(R (R Z6824 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,Z7336,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3854,(R Z7486 u58 58),(R Z269 u5 5)⟩,⟨(R u96 Z1242 96),Z5559,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2027,(R (R Z6430 u54 54) u118 118),Z2027,Z2027⟩,⟨(R u113 Z2939 113),Z6991,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4822,Z7597,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5813,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,(R (R Z6610 u54 54) u118 118),Z2231,Z2231⟩,⟨Z3147,Z7124,Z3147,Z3147⟩⟩,⟨⟨Z749,Z5077,(R (R Z7713 u54 54) u118 118),Z749⟩,⟨(R u96 Z1559 96),Z6058,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6747,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R Z7247 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z1077,Z5258,Z1077,Z1077⟩,⟨(R u67 Z1809 67),Z6246,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2614 113),(R (R Z6858 u54 54) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R Z7367 u58 58),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3874,(R (R (R Z7507 u18 18) u54 54) u118 118),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5586,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6466,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R Z7031 u58 58),Z3009,Z3009⟩⟩,⟨⟨(R Z613 u74 74),Z4877,(R (R Z7625 u54 54) u118 118),(R Z613 u74 74)⟩,⟨Z1466,Z5849,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z6652,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u118 118),(R (R Z7165 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5139,(R Z7773 u58 58),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1602 96),Z6108,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z6775,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,(R (R (R Z7286 u54 54) u74 74) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R Z1143 u118 118),Z5287,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6290,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2719 113),Z6893,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3647,Z7394,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R Z7400 u18 18),(R u1 Z37 1)⟩,⟨Z1148,Z5298,Z1148,Z1148⟩,⟨Z1911,Z6302,Z1911,Z1911⟩,⟨(R Z2731 u118 118),(R (R Z6903 u18 18) u74 74),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u67 Z332 67),Z3879,(R Z7513 u18 18),(R u67 Z332 67)⟩,⟨(R (R Z1329 u18 18) u58 58),Z5657,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),Z7036,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4903,(R Z7631 u58 58),Z621⟩,⟨Z1481,Z5864,Z1481,Z1481⟩,⟨(R u112 Z2280 112),(R (R (R Z6678 u54 54) u58 58) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3228,Z7172,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5144,(R Z7779 u58 58),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1607 96),Z6120,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z6781,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R Z7293 u18 18),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R Z7420 u58 58),Z141⟩,⟨Z1186,Z5417,Z1186,Z1186⟩,⟨(R Z1972 u98 98),Z6344,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2828,Z6928,Z2828,Z2828⟩⟩,⟨⟨Z377,Z4758,(R (R Z7543 u18 18) u58 58),Z377⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨Z2165,(R (R Z6516 u54 54) u118 118),Z2165,Z2165⟩,⟨Z3050,(R Z7083 u18 18),Z3050,Z3050⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4996,Z7663,(R (R Z670 u69 69) u73 73)⟩,⟨Z1508,(R Z5964 u74 74),Z1508,Z1508⟩,⟨Z2315,(R Z6708 u58 58),Z2315,Z2315⟩,⟨Z3264,(R (R Z7207 u18 18) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z989,Z5189,(R Z7812 u58 58),Z989⟩,⟨(R u96 Z1653 96),Z6162,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R Z6804 u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,(R Z7318 u18 18),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3823,(R Z7458 u58 58),(R u67 Z177 67)⟩,⟨(R u32 Z1215 32),Z5531,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,(R Z6398 u18 18),Z2009,Z2009⟩,⟨(R u116 Z2873 116),Z6970,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R Z480 u9 9),Z4782,(R Z7566 u18 18),(R Z480 u9 9)⟩,⟨Z1403,Z5741,Z1403,Z1403⟩,⟨Z2214,Z6586,Z2214,Z2214⟩,⟨Z3109,Z7105,Z3109,Z3109⟩⟩,⟨⟨Z735,Z5062,Z7697,Z735⟩,⟨(R u32 Z1532 32),Z6022,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z6733,Z2340,Z2340⟩,⟨Z3325,(R (R (R Z7233 u54 54) u74 74) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u116 Z1031 116),Z5234,(R (R Z7848 u54 54) u118 118),(R u116 Z1031 116)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R (R Z6214 u54 54) u74 74) u118 118),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2487 112),Z6831,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,Z7342,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z293,Z3859,(R Z7493 u18 18),Z293⟩,⟨Z1255,Z5565,Z1255,Z1255⟩,⟨(R u48 Z2038 48),(R Z6440 u58 58),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,Z7008,Z2984,Z2984⟩⟩,⟨⟨Z557,Z4846,Z7604,Z557⟩,⟨(R u32 Z1431 32),Z5825,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,Z6622,Z2239,Z2239⟩,⟨Z3155,Z7138,Z3155,Z3155⟩⟩,⟨⟨Z772,Z5106,(R (R (R Z7724 u54 54) u58 58) u118 118),Z772⟩,⟨(R u32 Z1574 32),Z6075,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z6756 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7264 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z1095,Z5263,Z1095,Z1095⟩,⟨(R u34 Z1822 34),Z6260,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2664 116),(R (R Z6874 u54 54) u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3615,Z7375,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3684,(R (R (R Z7406 u18 18) u54 54) u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1160,Z5306,Z1160,Z1160⟩,⟨(R (R Z1922 u69 69) u97 97),Z6314,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2797,(R Z6908 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R u67 Z344 67),Z3884,(R Z7518 u18 18),(R u67 Z344 67)⟩,⟨Z1338,Z5679,Z1338,Z1338⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6488,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R (R (R Z7048 u54 54) u74 74) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4912,Z7636,(R (R Z639 u5 5) u9 9)⟩,⟨Z1486,Z5871,Z1486,Z1486⟩,⟨(R u112 Z2287 112),(R (R Z6683 u54 54) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3248,(R Z7179 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z941,Z5148,(R (R Z7789 u54 54) u118 118),Z941⟩,⟨(R u32 Z1636 32),Z6128,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R Z6790 u58 58),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3441,(R Z7304 u58 58),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z155,Z3741,Z7425,Z155⟩,⟨Z1190,Z5459,Z1190,Z1190⟩,⟨Z1978,(R Z6354 u18 18),Z1978,Z1978⟩,⟨Z2833,Z6934,Z2833,Z2833⟩⟩,⟨⟨Z382,Z4769,(R Z7548 u18 18),Z382⟩,⟨Z1385,Z5705,Z1385,Z1385⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6523 u58 58),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3075 u58 58),(R Z7088 u18 18),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z678,Z5005,(R (R Z7668 u54 54) u118 118),Z678⟩,⟨Z1512,(R Z5974 u18 18),Z1512,Z1512⟩,⟨Z2326,Z6715,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7213 u18 18) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1014 u52 52),Z5203,Z7817,(R Z1014 u52 52)⟩,⟨(R u96 Z1657 96),(R Z6170 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R (R Z6813 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3506,(R (R Z7327 u54 54) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3827,(R (R Z7469 u54 54) u118 118),(R Z193 u66 66)⟩,⟨(R u32 Z1221 32),Z5538,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z6408,Z2017,Z2017⟩,⟨(R u113 Z2927 113),Z6981,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4803,Z7576,Z512⟩,⟨Z1408,Z5745,Z1408,Z1408⟩,⟨Z2219,Z6594,Z2219,Z2219⟩,⟨(R Z3128 u57 57),(R (R Z7113 u54 54) u118 118),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z739,Z5066,Z7704,Z739⟩,⟨(R u96 Z1546 96),(R Z6034 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,Z6737,Z2344,Z2344⟩,⟨Z3331,(R Z7239 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z1044,Z5249,Z1044,Z1044⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6229 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6838,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3555,Z7349,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3863,(R (R Z7498 u18 18) u58 58),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5576,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6446,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u114 114),(R (R Z7017 u54 54) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z567,Z4859,(R Z7609 u58 58),Z567⟩,⟨(R u96 Z1445 96),Z5829,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6628,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3181 u58 58),Z7143,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z777,Z5116,Z7728,Z777⟩,⟨(R u32 Z1579 32),Z6086,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R (R Z6761 u58 58) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R Z7270 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1122,Z5267,Z1122,Z1122⟩,⟨(R u116 Z1852 116),(R (R Z6276 u54 54) u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2674 116),(R Z6878 u58 58),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3619,(R Z7380 u58 58),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3703,(R Z7410 u18 18),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1167,Z5357,Z1167,Z1167⟩,⟨(R u34 Z1929 34),Z6322,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6913 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z4739,(R Z7531 u18 18),Z353⟩,⟨Z1351,Z5684,Z1351,Z1351⟩,⟨(R Z2130 u97 97),Z6500,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3042,Z7059,Z3042,Z3042⟩⟩,⟨⟨Z647,Z4926,Z7642,Z647⟩,⟨Z1499,(R (R Z5934 u54 54) u118 118),Z1499,Z1499⟩,⟨Z2305,(R Z6692 u58 58),Z2305,Z2305⟩,⟨Z3253,(R (R Z7188 u18 18) u74 74),Z3253,Z3253⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5164,(R Z7794 u58 58),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z6140,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),(R Z6794 u18 18),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3447,(R Z7308 u18 18),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z7432,Z161⟩,⟨Z1196,Z5487,Z1196,Z1196⟩,⟨Z1989,(R Z6370 u18 18),Z1989,Z1989⟩,⟨Z2837,(R Z6943 u58 58),Z2837,Z2837⟩⟩,⟨⟨Z400,Z4773,(R (R (R Z7557 u18 18) u54 54) u118 118),Z400⟩,⟨Z1394,Z5724,Z1394,Z1394⟩,⟨Z2193,Z6530,Z2193,Z2193⟩,⟨Z3081,(R Z7093 u18 18),Z3081,Z3081⟩⟩,⟨⟨Z694,Z5028,(R (R (R Z7679 u54 54) u58 58) u118 118),Z694⟩,⟨Z1516,Z5994,Z1516,Z1516⟩,⟨Z2330,Z6722,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1019 116),Z5224,(R (R Z7826 u54 54) u118 118),(R u116 Z1019 116)⟩,⟨(R u34 Z1725 34),(R Z6182 u74 74),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2478 112),Z6817,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,Z7332,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z263,Z3831,(R (R Z7482 u54 54) u118 118),Z263⟩,⟨(R u96 Z1236 96),Z5543,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,Z6420,Z2024,Z2024⟩,⟨(R u113 Z2934 113),Z6988,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4817,Z7584,Z531⟩,⟨Z1412,Z5785,Z1412,Z1412⟩,⟨Z2228,Z6600,Z2228,Z2228⟩,⟨Z3139,Z7119,Z3139,Z3139⟩⟩,⟨⟨Z746,Z5070,(R Z7709 u58 58),Z746⟩,⟨(R u96 Z1556 96),Z6044,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z6744,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7244 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5255,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u67 Z1798 67),Z6236,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6853 u58 58),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3561,Z7362,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z309,Z3869,(R Z7503 u18 18),Z309⟩,⟨Z1293,Z5582,Z1293,Z1293⟩,⟨(R u112 Z2064 112),Z6458,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R (R (R Z7028 u54 54) u58 58) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z590,Z4868,Z7617,Z590⟩,⟨(R u96 Z1452 96),Z5834,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z6644 u58 58),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3206 u118 118),(R Z7155 u58 58),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5132,Z7769,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1599 96),Z6099,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6767,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,(R (R (R Z7283 u54 54) u74 74) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z1129,Z5277,Z1129,Z1129⟩,⟨Z1871,(R Z6284 u58 58),Z1871,Z1871⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6883,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3642,(R (R Z7391 u54 54) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3710,Z7415,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1177,Z5389,Z1177,Z1177⟩,⟨(R u34 Z1942 34),Z6334,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2818,Z6923,Z2818,Z2818⟩⟩,⟨⟨Z360,Z4751,(R Z7537 u18 18),Z360⟩,⟨Z1360,Z5694,Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),Z6507,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3046,(R (R Z7077 u54 54) u118 118),Z3046,Z3046⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4960,(R Z7657 u58 58),(R (R Z665 u69 69) u73 73)⟩,⟨Z1504,Z5956,Z1504,Z1504⟩,⟨Z2311,(R Z6701 u58 58),Z2311,Z2311⟩,⟨Z3259,(R (R Z7202 u18 18) u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u67 Z970 67),Z5183,(R (R Z7808 u54 54) u118 118),(R u67 Z970 67)⟩,⟨(R u96 Z1649 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R Z6799 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,(R Z7313 u18 18),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3764,Z7442,(R Z165 u3 3)⟩,⟨Z1200,Z5521,Z1200,Z1200⟩,⟨Z2001,(R Z6388 u18 18),Z2001,Z2001⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z6958 u18 18),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z471,Z4778,(R Z7562 u18 18),Z471⟩,⟨Z1399,Z5730,Z1399,Z1399⟩,⟨Z2205,Z6574,Z2205,Z2205⟩,⟨(R u116 Z3093 116),Z7099,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z720 u74 74),Z5058,Z7684,(R Z720 u74 74)⟩,⟨(R u32 Z1521 32),(R (R Z6010 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,Z6727,Z2335,Z2335⟩,⟨Z3321,(R Z7227 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z1027,Z5230,(R (R Z7844 u54 54) u118 118),Z1027⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6190 u74 74),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2482 112),Z6825,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,(R (R Z7338 u54 54) u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3855,Z7488,(R Z270 u5 5)⟩,⟨(R u96 Z1244 96),Z5560,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2028,(R (R Z6432 u54 54) u118 118),Z2028,Z2028⟩,⟨Z2942,Z7002,Z2942,Z2942⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4823,(R (R Z7600 u54 54) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5815,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2235,(R (R Z6611 u54 54) u118 118),Z2235,Z2235⟩,⟨Z3151,(R Z7125 u58 58),Z3151,Z3151⟩⟩,⟨⟨Z761,Z5083,Z7714,Z761⟩,⟨(R u96 Z1560 96),Z6066,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z6748 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R Z7257 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5259,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u67 Z1810 67),Z6248,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2615 113),Z6859,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3579,Z7368,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3875,(R Z7508 u18 18),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5603,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6468,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,Z7032,Z3018,Z3018⟩⟩,⟨⟨(R Z614 u74 74),Z4878,(R (R Z7626 u54 54) u118 118),(R Z614 u74 74)⟩,⟨Z1471,Z5855,Z1471,Z1471⟩,⟨(R u112 Z2273 112),(R (R Z6673 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z7166 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5140,Z7774,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1603 96),Z6110,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R Z6776 u58 58),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,(R (R Z7287 u58 58) u74 74),Z3427,Z3427⟩⟩,⟨⟨(R Z1144 u118 118),Z5288,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6292,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2720 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3649,(R Z7396 u58 58),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3668,(R Z7402 u18 18),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1149,Z5303,Z1149,Z1149⟩,⟨(R Z1918 u97 97),Z6304,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2787,(R Z6904 u74 74),Z2787,Z2787⟩⟩,⟨⟨(R u67 Z333 67),Z3880,(R Z7514 u18 18),(R u67 Z333 67)⟩,⟨(R Z1330 u58 58),Z5658,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2084,(R Z6482 u58 58),Z2084,Z2084⟩,⟨Z3026,(R (R Z7039 u18 18) u74 74),Z3026,Z3026⟩⟩,⟨⟨Z622,Z4904,Z7632,Z622⟩,⟨Z1483,Z5865,Z1483,Z1483⟩,⟨(R u112 Z2281 112),(R (R (R Z6680 u54 54) u58 58) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,(R (R Z7174 u18 18) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5145,Z7780,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z6122,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z6782,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,Z7294,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z152,Z3733,Z7421,Z152⟩,⟨Z1187,Z5422,Z1187,Z1187⟩,⟨(R Z1974 u118 118),Z6346,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2830,Z6931,Z2830,Z2830⟩⟩,⟨⟨Z378,Z4760,(R Z7544 u18 18),Z378⟩,⟨Z1376,Z5702,Z1376,Z1376⟩,⟨Z2168,Z6520,Z2168,Z2168⟩,⟨Z3051,(R Z7084 u18 18),Z3051,Z3051⟩⟩,⟨⟨Z671,Z4997,(R Z7664 u58 58),Z671⟩,⟨Z1509,Z5966,Z1509,Z1509⟩,⟨Z2318,Z6710,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7208 u18 18) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z995,Z5192,Z7813,Z995⟩,⟨(R u96 Z1654 96),Z6164,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6805 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R Z7319 u18 18),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z185,Z3824,Z7459,Z185⟩,⟨(R u32 Z1216 32),Z5534,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6402,Z2014,Z2014⟩,⟨(R Z2890 u118 118),Z6971,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z481 u9 9),Z4783,Z7567,(R Z481 u9 9)⟩,⟨Z1404,Z5742,Z1404,Z1404⟩,⟨Z2215,Z6588,Z2215,Z2215⟩,⟨Z3115,Z7106,Z3115,Z3115⟩⟩,⟨⟨Z736,Z5063,Z7698,Z736⟩,⟨(R u32 Z1533 32),Z6026,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,(R Z6734 u18 18),Z2341,Z2341⟩,⟨Z3326,(R (R Z7235 u58 58) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u116 Z1034 116),Z5242,Z7851,(R u116 Z1034 116)⟩,⟨Z1765,(R (R (R Z6216 u54 54) u74 74) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R Z6834 u54 54) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z7344,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3860,(R Z7494 u18 18),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5573,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z6442,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,(R (R Z7011 u54 54) u118 118),Z2985,Z2985⟩⟩,⟨⟨(R u67 Z558 67),Z4848,Z7605,(R u67 Z558 67)⟩,⟨(R u32 Z1432 32),Z5826,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,Z6624,Z2240,Z2240⟩,⟨Z3156,(R (R Z7140 u54 54) u118 118),Z3156,Z3156⟩⟩,⟨⟨Z773,Z5107,(R (R Z7725 u54 54) u118 118),Z773⟩,⟨(R u32 Z1575 32),Z6076,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R Z6757 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,(R (R (R Z7267 u54 54) u74 74) u118 118),Z3388,Z3388⟩⟩,⟨⟨Z1098,Z5264,Z1098,Z1098⟩,⟨(R u34 Z1831 34),Z6264,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 Z2671 116),(R (R (R Z6875 u54 54) u58 58) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3616,Z7376,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3697,(R Z7407 u18 18),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1161,Z5309,Z1161,Z1161⟩,⟨(R (R Z1923 u69 69) u97 97),Z6316,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2807,(R Z6909 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R u67 Z345 67),Z3885,(R (R Z7519 u18 18) u58 58),(R u67 Z345 67)⟩,⟨Z1340,Z5681,Z1340,Z1340⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6490,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R (R Z7050 u58 58) u74 74),Z3035,Z3035⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4916,(R (R Z7638 u54 54) u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨Z1490,Z5872,Z1490,Z1490⟩,⟨Z2295,(R (R Z6684 u54 54) u118 118),Z2295,Z2295⟩,⟨Z3250,(R (R (R Z7183 u54 54) u74 74) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5152,(R (R Z7790 u54 54) u118 118),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1642 32),Z6134,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z6791,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3443,Z7305,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R (R Z7429 u54 54) u118 118),Z158⟩,⟨Z1192,Z5464,Z1192,Z1192⟩,⟨Z1984,(R Z6356 u18 18),Z1984,Z1984⟩,⟨Z2834,Z6935,Z2834,Z2834⟩⟩,⟨⟨Z383,Z4770,(R (R Z7549 u18 18) u58 58),Z383⟩,⟨Z1388,Z5706,Z1388,Z1388⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6524 u58 58),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3077 u52 52),(R (R (R Z7090 u18 18) u54 54) u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z679,Z5006,(R Z7670 u58 58),Z679⟩,⟨Z1513,Z5978,Z1513,Z1513⟩,⟨Z2327,Z6716,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7214 u18 18) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5211,(R (R Z7823 u54 54) u118 118),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u96 Z1658 96),(R Z6174 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6814,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3508,Z7328,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z247,Z3828,(R (R Z7479 u54 54) u118 118),Z247⟩,⟨(R u96 Z1229 96),Z5539,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z6414,Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z6983,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z518,Z4805,Z7577,Z518⟩,⟨Z1409,Z5746,Z1409,Z1409⟩,⟨Z2223,Z6595,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7115 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z740,Z5067,Z7705,Z740⟩,⟨(R u96 Z1547 96),(R Z6036 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,Z6739,Z2345,Z2345⟩,⟨Z3333,(R Z7240 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5252,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6230 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6848,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3557,(R Z7350 u58 58),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3864,(R Z7499 u18 18),(R Z299 u66 66)⟩,⟨Z1281,Z5577,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6448,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u114 114),Z7018,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z568,Z4860,Z7610,Z568⟩,⟨(R u96 Z1446 96),Z5830,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R (R Z6636 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3182 u54 54),Z7144,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5122,Z7729,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1580 32),(R Z6090 u58 58),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R Z6762 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,(R Z7271 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1124,Z5269,Z1124,Z1124⟩,⟨(R u116 Z1854 116),Z6280,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6879,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3620,(R (R Z7388 u54 54) u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3704,Z7411,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1172,Z5362,Z1172,Z1172⟩,⟨(R u34 Z1931 34),Z6324,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2815,(R (R Z6914 u58 58) u74 74),Z2815,Z2815⟩⟩,⟨⟨Z354,Z4742,(R (R (R Z7534 u18 18) u54 54) u118 118),Z354⟩,⟨(R Z1354 u74 74),Z5685,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6504,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3043,(R (R Z7063 u54 54) u118 118),Z3043,Z3043⟩⟩,⟨⟨Z648,Z4932,Z7652,Z648⟩,⟨Z1500,Z5938,Z1500,Z1500⟩,⟨Z2306,Z6694,Z2306,Z2306⟩,⟨Z3255,(R Z7189 u74 74),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5171,(R Z7795 u58 58),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z6142,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z6795 u18 18),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3449,(R Z7309 u18 18),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3761,Z7435,(R Z162 u3 3)⟩,⟨Z1197,Z5501,Z1197,Z1197⟩,⟨Z1990,(R Z6374 u18 18),Z1990,Z1990⟩,⟨Z2838,Z6945,Z2838,Z2838⟩⟩,⟨⟨Z403,Z4774,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),Z403⟩,⟨Z1395,Z5726,Z1395,Z1395⟩,⟨Z2200,Z6532,Z2200,Z2200⟩,⟨(R u116 Z3086 116),(R Z7094 u18 18),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z695,Z5042,(R (R Z7680 u54 54) u118 118),Z695⟩,⟨Z1517,Z5996,Z1517,Z1517⟩,⟨Z2332,Z6723,Z2332,Z2332⟩,⟨Z3317,(R Z7223 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u116 Z1022 116),Z5225,Z7829,(R u116 Z1022 116)⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6184 u74 74),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2479 112),Z6818,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,Z7334,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z267,Z3832,(R Z7483 u58 58),Z267⟩,⟨(R u96 Z1238 96),Z5553,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6422,Z2025,Z2025⟩,⟨(R u113 Z2936 113),(R Z6989 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4820,Z7586,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5788,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2229,Z6602,Z2229,Z2229⟩,⟨Z3145,Z7120,Z3145,Z3145⟩⟩,⟨⟨Z747,Z5071,Z7710,Z747⟩,⟨(R u96 Z1557 96),Z6050,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z6745 u58 58),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R (R Z7245 u58 58) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z1070,Z5256,Z1070,Z1070⟩,⟨(R u67 Z1800 67),Z6242,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2612 113),Z6854,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,(R (R Z7365 u54 54) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z310,Z3871,(R Z7504 u18 18),Z310⟩,⟨(R (R Z1301 u73 73) u81 81),Z5583,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6460,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,(R (R Z7029 u54 54) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z591,Z4870,(R (R Z7623 u54 54) u118 118),Z591⟩,⟨(R u96 Z1457 96),Z5836,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6646,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,(R (R Z7163 u54 54) u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5133,(R (R Z7771 u54 54) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1600 96),(R Z6102 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z6771,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,(R (R (R (R Z7284 u54 54) u58 58) u74 74) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z1133,Z5284,Z1133,Z1133⟩,⟨Z1873,Z6286,Z1873,Z1873⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6884 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3644,(R Z7392 u58 58),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3716,Z7416,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1178,Z5391,Z1178,Z1178⟩,⟨Z1954,Z6336,Z1954,Z1954⟩,⟨Z2821,Z6924,Z2821,Z2821⟩⟩,⟨⟨Z366,Z4752,(R Z7538 u18 18),Z366⟩,⟨Z1362,Z5695,Z1362,Z1362⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨Z3047,Z7078,Z3047,Z3047⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4968,Z7658,(R (R Z666 u69 69) u73 73)⟩,⟨Z1505,Z5958,Z1505,Z1505⟩,⟨Z2312,(R Z6703 u58 58),Z2312,Z2312⟩,⟨Z3260,(R (R Z7203 u18 18) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u67 Z979 67),Z5184,(R (R (R Z7809 u54 54) u58 58) u118 118),(R u67 Z979 67)⟩,⟨(R u96 Z1650 96),Z6154,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z6801 u18 18) u54 54) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,(R (R (R Z7315 u18 18) u54 54) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3820,Z7443,(R u67 Z173 67)⟩,⟨(R u32 Z1203 32),Z5524,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2002,(R (R Z6389 u18 18) u58 58),Z2002,Z2002⟩,⟨(R Z2865 u52 52),Z6960,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z472,Z4779,(R Z7563 u18 18),Z472⟩,⟨Z1400,Z5731,Z1400,Z1400⟩,⟨Z2207,Z6576,Z2207,Z2207⟩,⟨Z3101,(R (R Z7102 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z721,Z5059,(R Z7685 u58 58),Z721⟩,⟨(R u32 Z1522 32),(R (R Z6012 u54 54) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R Z6728 u58 58),Z2336,Z2336⟩,⟨Z3322,(R Z7229 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u116 Z1028 116),Z5231,(R (R Z7845 u54 54) u118 118),(R u116 Z1028 116)⟩,⟨(R u34 Z1730 34),(R Z6198 u74 74),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2483 112),(R Z6826 u58 58),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,Z7339,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z287,Z3856,(R Z7489 u18 18),Z287⟩,⟨(R u96 Z1245 96),Z5561,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2029,Z6434,Z2029,Z2029⟩,⟨Z2976,(R (R Z7004 u54 54) u118 118),Z2976,Z2976⟩⟩,⟨⟨Z548,Z4824,Z7601,Z548⟩,⟨(R u32 Z1425 32),Z5816,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,(R (R Z6612 u54 54) u118 118),Z2236,Z2236⟩,⟨Z3152,Z7126,Z3152,Z3152⟩⟩,⟨⟨Z764,Z5092,(R Z7715 u58 58),Z764⟩,⟨(R u96 Z1561 96),Z6070,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),(R Z6749 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,(R (R (R Z7260 u54 54) u74 74) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5260,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u67 Z1811 67),Z6250,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2616 113),(R Z6860 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,Z7369,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3876,(R (R Z7509 u18 18) u58 58),(R (R Z323 u3 3) u5 5)⟩,⟨Z1307,Z5624,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6474 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7033,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z616,Z4880,Z7628,Z616⟩,⟨Z1477,Z5856,Z1477,Z1477⟩,⟨(R u112 Z2274 112),(R (R Z6674 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z7167 u58 58),Z3222,Z3222⟩⟩,⟨⟨Z920,Z5141,Z7775,Z920⟩,⟨(R u96 Z1604 96),Z6112,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z6778,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,(R (R Z7290 u58 58) u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z1145 u118 118),Z5289,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6294 u18 18),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6897,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3651,Z7397,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37421 ok37421)
