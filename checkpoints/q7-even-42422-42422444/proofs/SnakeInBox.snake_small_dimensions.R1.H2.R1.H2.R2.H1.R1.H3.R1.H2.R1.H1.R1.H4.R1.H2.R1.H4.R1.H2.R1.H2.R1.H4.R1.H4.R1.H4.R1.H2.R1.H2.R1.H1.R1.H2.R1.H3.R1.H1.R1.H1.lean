import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33447 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1098953083653898248) (lf 1106053) (lf 1106053)) (node (lf 846773498580123812) (lf 135247849242644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7718264915) (lf 9076707902657212792870) (lf 7718264915) (lf 7718264915)) (lf 1135045110511911098)) (node (node (lf 7526974222789667537028) (lf 639588114242846732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3825639449) (lf 1044950569250865172) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 9076843027138708570180) (lf 138003542139083) (lf 138003542139083)) (lf 3309863)) (node (node (lf 118759605141657) (lf 9224263826554996965388) (lf 118759605141657) (lf 118759605141657)) (node (lf 1630403) (lf 945864778902454294) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 3252619)) (node (node (lf 161631833538599) (lf 90169483231246) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410416455883) (lf 9224317877447106904090) (lf 120410416455883) (lf 120410416455883)) (lf 1135043461982748884) (lf 7896134307331279798330))) (node (node (node (lf 13355786375) (lf 8560027915313891016712) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 882795691481792532) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 9002893906963499352106) (lf 134705007206611) (lf 134705007206611)) (lf 115457138711704186634616894)) (node (node (lf 113810124972175) (lf 882782497342128140) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751533025091610) (lf 747682203089190934) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869901) (lf 137452242026566) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 981886983952629915) (lf 137448349712396) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412670172895966150788) (lf 15570108438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9150666052579048063144) (lf 7600743184681767469072)) (node (node (lf 31338833174537) (lf 93468018163726) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849541) (lf 7231889378995314442276) (lf 121509793849541) (lf 121509793849541)) (lf 136905775440087) (lf 1318934))) (node (node (node (lf 7379454313395251101828) (lf 93467615510536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686383) (lf 1107976775717404692) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 115460130095146) (lf 135804250415303) (lf 135804250415303)) (lf 3252619)) (node (node (lf 114908697059469) (lf 945832893064855564) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107373) (lf 945846087204503574) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 9003056058540317540434) (lf 14967070935) (lf 14967070935)) (lf 3342667)) (node (node (lf 122606218076303) (lf 1107963581577723918) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489704943750) (lf 9224110711864247484442) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523751503) (lf 7896134288639582126104)) (node (node (lf 128104447385737) (lf 7748542316153569624078) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300559) (lf 8560199067492894195748) (lf 114912858300559) (lf 114912858300559)) (lf 136905775456473) (lf 7231763262812585050120))) (node (node (node (lf 1206988891270283277) (lf 9002920909869565952008) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16443187381) (lf 1098986069003108372) (lf 16443187381) (lf 16443187381)) (node (lf 14564368585) (lf 108864805060676) (lf 14564368585) (lf 14564368585)) (lf 3490065)) (node (node (lf 679963) (lf 8560036924712169029644) (lf 679963) (lf 679963)) (node (lf 12819292335) (lf 909820588183601174) (lf 12819292335) (lf 12819292335)) (lf 1777873) (lf 3211625)) (node (node (lf 160532187676709) (lf 6125012664882062114830) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595147913) (lf 7748515301152875118618) (lf 128106595147913) (lf 128106595147913)) (lf 7852679251) (lf 7600842277067709333544)) (node (node (lf 129205167055019) (lf 135249460641806) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448525) (lf 7453250308979743342630) (lf 14027448525) (lf 14027448525)) (lf 69827243499579) (lf 945830694041583624)))) (node (node (node (node (lf 1597575) (lf 7231817306008113594376) (lf 1597575) (lf 1597575)) (node (lf 846773498580074636) (lf 765696601867108372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860996235458) (lf 9076843010646034153510) (lf 119860996235458) (lf 119860996235458)) (lf 68727732084797)) (node (node (lf 7527046286980976582788) (lf 7231763265011608305676) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639129) (lf 1126015363751493652) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356811) (lf 137452107808836) (lf 138003676356811) (lf 138003676356811)) (lf 3244331)) (node (node (lf 50029859676187) (lf 9002920912068589207564) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857270853) (lf 1126008766681628694) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 15638257863) (lf 3187075)) (node (node (lf 100617059360903) (lf 6272640660667535507470) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 9224416956638909235226) (lf 129207314800843) (lf 129207314800843)) (lf 1135041811574325428) (lf 9371873843126332932172))) (node (node (node (lf 891803995215036551) (lf 9224110701968642834440) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 855780697969082534) (lf 1044925280483049492) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 990910679573217476) (lf 7748524317148222898218) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153061709118423230)) (node (node (lf 113811198828687) (lf 1044912086343385100) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916399583387) (lf 909811792090447894) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 9224317903835385970762) (lf 14832853197) (lf 14832853197)) (lf 3293509)) (node (node (lf 15944730714125) (lf 78066802130958) (lf 15944730714125) (lf 15944730714125)) (node (lf 179225630408775) (lf 16375513110) (lf 179225630408775) (lf 179225630408775)) (lf 9150666052578913616040) (lf 7822347307946563190800)) (node (node (lf 97318121824421) (lf 7453367389375915655182) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 93469494558756) (lf 121509793800333) (lf 121509793800333)) (lf 140204310192311) (lf 630578715964833800))) (node (node (node (lf 9597722763) (lf 7305793433487435923464) (lf 9597722763) (lf 9597722763)) (node (lf 11879653521) (lf 909820588183601172) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068487) (lf 127554758180906) (lf 135804653068487) (lf 135804653068487)) (lf 3547567)) (node (node (lf 97316510998665) (lf 1107962482066112524) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058205) (lf 1107975676205760534) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 135254024044626) (lf 14967038159) (lf 14967038159)) (lf 3318163)) (node (node (lf 999903581619609742) (lf 747675606019391502) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259987013) (lf 91269800181786) (lf 57729259987013) (lf 57729259987013)) (lf 1648386740367212622) (lf 6420223628153316507676)) (node (node (lf 8560081976655523119240) (lf 9076707889463073259534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609439694991) (lf 9224281854147646013476) (lf 122609439694991) (lf 122609439694991)) (lf 136905641238713) (lf 8559928836122088685576))) (node (node (node (lf 112709673787531) (lf 115457848393736) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675520925860) (lf 945864778902454292) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564270233) (lf 7748542345840383574084) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 2080579607) (lf 7231889365801174908940) (lf 2080579607) (lf 2080579607)) (node (lf 17114325167) (lf 1098971775351734294) (lf 17114325167) (lf 17114325167)) (lf 23757471850) (lf 3244399)) (node (node (lf 99517413499013) (lf 7748326143371455447054) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 9076680874462378754074) (lf 119310502109321) (lf 119310502109321)) (lf 2007157) (lf 9371846801737359360040)) (node (node (lf 1053944578930204810) (lf 9224480000436622770190) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027432137) (lf 9002776811174164250662) (lf 14027432137) (lf 14027432137)) (lf 114248065300118170422165562) (lf 1107960283042840584)))) (node (node (node (node (lf 11074084997) (lf 9002704737087451774984) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 945840589646282772) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 9076897053841562697766) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606975676)) (node (node (lf 43433863553039) (lf 78074720927756) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 1126027458379579412) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 8560199086184591867974) (lf 138003407855771) (lf 138003407855771)) (lf 3391789)) (node (node (lf 6107160603) (lf 115458116829196) (lf 6107160603) (lf 6107160603)) (node (lf 117111747322053) (lf 1098989367538040854) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3309947)) (node (node (lf 1035923583082487942) (lf 91268994875406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058123378647646346) (lf 9224480007033692536858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826975260759) (lf 270356))) (node (node (node (lf 1188989886728896521) (lf 8560036922513145774088) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 855780147877691534) (lf 765703198936973332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232641470535) (lf 9224263843047671382058) (lf 52232641470535) (lf 52232641470535)) (lf 1056889)) (node (node (lf 7600842271574581174410) (lf 1125976880844013580) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 138001528610987) (lf 1098962979258581014) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353237) (lf 9224416983027188301898) (lf 16980353237) (lf 16980353237)) (lf 3227975)) (node (node (lf 990879889489084556) (lf 765690004797292558) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023060679) (lf 1126034055449444374) (lf 127008023060679) (lf 127008023060679)) (lf 876587) (lf 9371648634557661675544)) (node (node (lf 97318121824393) (lf 9002893891570336563214) (lf 97318121824393) (lf 97318121824393)) (node (lf 990906280989720716) (lf 7305793448880598712356) (lf 990906280989720716) (lf 990906280989720716)) (lf 1144050661371592886) (lf 7748263089678137262088))) (node (node (node (lf 10403045515) (lf 107761266884616) (lf 10403045515) (lf 10403045515)) (node (lf 12550856885) (lf 1098971775351734292) (lf 12550856885) (lf 12550856885)) (node (lf 1108007568621101254) (lf 134151828045866) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3326217)) (node (node (lf 7674638256168252850316) (lf 8559982881516640485388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 909818389160312854) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 135255500439656) (lf 14966972575) (lf 14966972575)) (lf 3539297)) (node (node (lf 270353) (lf 909805195020648462) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 7305676349792728727578) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 6420241643651337650206)) (node (node (lf 1400875) (lf 9002956941965119864846) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 9076843009546522525732) (lf 936862535504150670) (lf 936862535504150670)) (lf 9445854497302006923448) (lf 9224011622776840503304))) (node (node (node (lf 95118293082253) (lf 127552476479496) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 1107994367903711252) (lf 16577405111) (lf 16577405111)) (node (lf 67626341195851) (lf 9076707919149887209540) (lf 67626341195851) (lf 67626341195851)) (lf 3195173)) (node (node (lf 3691241495) (lf 9224137725765430362124) (lf 3691241495) (lf 3691241495)) (node (lf 1564861) (lf 909834881834975254) (lf 1564861) (lf 1564861)) (lf 1925351) (lf 3342703)) (node (node (lf 1026915284316102788) (lf 9076491716680959082510) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8560262142083443769540) (lf 9002902905366661087258) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13724936103172250681396) (lf 8855337970971087274030)) (node (node (lf 24741897609229) (lf 93461307113492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 8560172046994641551398) (lf 14027399313) (lf 14027399313)) (lf 139105067032763) (lf 747672307484508168)))) (node (node (node (node (lf 13221798021) (lf 6272631650169745866760) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510375) (lf 1107970178647539732) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632852) (lf 7453367404769078444074) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833463)) (node (node (lf 1216014783430770703) (lf 76967290503180) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1531963) (lf 1108019656671526932) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 9076743949046417866822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 120409073885339) (lf 127552744914956) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172896167502018) (lf 14093533206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642281) (lf 3359103)) (node (node (lf 26940786663461) (lf 7305676343195658960910) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688581) (lf 7453232293481722200100) (lf 51132458688581) (lf 51132458688581)) (lf 13798732086666477846582) (lf 135248588226580))) (node (node (node (lf 92918464454789) (lf 7305676339897124077576) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703057) (lf 945847186716147732) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 9002920928561263624234) (lf 65426780905495) (lf 65426780905495)) (lf 2105593)) (node (node (lf 9346855575561) (lf 765688905285681164) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150619963546) (lf 765702099425329174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 9076897073632771997770) (lf 16980353181) (lf 16980353181)) (lf 3162443)) (node (node (lf 1302559) (lf 945833992576466958) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093634) (lf 7305649328194964455450) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846250187) (lf 6420223625954293252120)) (node (node (lf 128104447402121) (lf 108861181181966) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989323) (lf 9076680879959936892964) (lf 6375989323) (lf 6375989323)) (lf 66528440393833) (lf 639585915219591176))) (node (node (node (lf 13624369291) (lf 7748524298456525225992) (lf 13624369291) (lf 13624369291)) (node (lf 1523894) (lf 909834881834975252) (lf 1523894) (lf 1523894)) (node (lf 14564384981) (lf 9224471008630530801706) (lf 14564384981) (lf 14564384981)) (lf 3293455)) (node (node (lf 221205) (lf 9224065668171392303116) (lf 221205) (lf 221205)) (node (lf 12819325111) (lf 1107976775717404694) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 135256305746036) (lf 1827033) (lf 1827033)) (lf 3260771)) (node (node (lf 1319057) (lf 1098956382188781582) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 9002776804577094483994) (lf 110514274869385) (lf 110514274869385)) (lf 140753663492272) (lf 7600896314765679738910)) (node (node (lf 1342130966965370923) (lf 9003056021156922195982) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1712209) (lf 9224471005331995918372) (lf 1712209) (lf 1712209)) (lf 69827377979483) (lf 765686706262409224))) (node (node (node (lf 112710479093893) (lf 137448081276936) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577388711) (lf 13556596756) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608357357961242) (lf 9002956971651933814852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407)) (node (node (lf 84628054252200188107210772) (lf 9002893890470824935436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 1098986069003108374) (lf 1548465) (lf 1548465)) (lf 16443580645) (lf 3539313)) (node (node (lf 30239724216359) (lf 7231862345302922264590) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 8560235090792355086362) (lf 1663051) (lf 1663051)) (lf 139104664461525) (lf 8855364992568851546158)) (node (node (lf 103915460059301) (lf 115454224023572) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 108862791794726) (lf 6107603027) (lf 6107603027)) (lf 138004481663163) (lf 909801896485765128))))) (node (node (node (node (node (lf 1138821) (lf 1107960283042856968) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 137447140933652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410953392339) (lf 9224281855247157641254) (lf 120410953392339) (lf 120410953392339)) (lf 1144052309766652090)) (node (node (lf 7527046280383705464964) (lf 639588114377064460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639529) (lf 14093533204) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066955) (lf 9224416979728653418564) (lf 122610245066955) (lf 122610245066955)) (lf 3326247)) (node (node (lf 972878685320454280) (lf 7748542315054057996300) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1663171) (lf 1044943972181000214) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 3277175)) (node (node (lf 100617059377319) (lf 9002749776382260445198) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509478091) (lf 127553684439066) (lf 129206509478091) (lf 129206509478091)) (lf 1135043461982748852) (lf 8855365006862502707272))) (node (node (node (lf 11208351879) (lf 90169080578056) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 891802890870751252) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704470319301) (lf 9076680883258471776298) (lf 134704470319301) (lf 134704470319301)) (lf 140204578889951)) (node (node (lf 113811198713999) (lf 891789696731086860) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107371) (lf 765696601867108374) (lf 12685107371) (lf 12685107371)) (node (lf 6241820749) (lf 8560235117180634153034) (lf 6241820749) (lf 6241820749)) (lf 3178821)) (node (node (lf 981886983818403978) (lf 9076897039547911536652) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1630279) (lf 1099005860212703254) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 6420223621556246741008)) (node (node (lf 57727112241161) (lf 9076563774274997141518) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 7305676355290286866468) (lf 112713566560397) (lf 112713566560397)) (lf 136905775440055) (lf 2105366))) (node (node (node (lf 7379454317793297612932) (lf 9002776794681489833992) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686313) (lf 1125991174495322132) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 9002956957358282653738) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 97316511015049) (lf 1044912086343401484) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107357) (lf 1044925280483049494) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 9076843034835289964626) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 855771900802187406) (lf 1125977980355641358) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1646665) (lf 6272640667264605274138) (lf 1646665) (lf 1646665)) (lf 8523751471) (lf 6420178592157042720796)) (node (node (lf 128104984289417) (lf 8560199055398266290190) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912858267791) (lf 111061680865316) (lf 114912858267791) (lf 114912858267791)) (lf 136905775456441) (lf 7305550239107557474312))) (node (node (node (lf 1207006484530069517) (lf 9076707886164538376200) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685058213) (lf 1107993268392067092) (lf 12685058213) (lf 12685058213)) (node (lf 16711885013) (lf 9002902928456405270596) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 5704458261) (lf 91268860657676) (lf 5704458261) (lf 5704458261)) (node (lf 12819292319) (lf 945849385739436054) (lf 12819292319) (lf 12819292319)) (lf 1777825) (lf 3309929)) (node (node (lf 99517413531813) (lf 6272586617472006963214) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 8560172040397571784730) (lf 128107132035269) (lf 128107132035269)) (lf 8255365235) (lf 7895990182247599030312)) (node (node (lf 837765199746654346) (lf 137448483930126) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448521) (lf 7748398214159633039398) (lf 14027448521) (lf 14027448521)) (lf 67627683373115) (lf 1044909887320129544)))) (node (node (node (node (lf 1597579) (lf 7748326140072920563720) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 882790193923571732) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 9224416963235979001894) (lf 119861130453186) (lf 119861130453186)) (lf 14020102025498824769596)) (node (node (lf 1171471) (lf 7453124193896525578252) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 15570108436) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 9076897070334237114436) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 3959660571) (lf 9076707888363561631756) (lf 3959660571) (lf 3959660571)) (node (lf 178125984563269) (lf 945866977925742614) (lf 178125984563269) (lf 178125984563269)) (lf 15638257831) (lf 3219847)) (node (node (lf 127005875364007) (lf 7231871352502177021966) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 135250265948186) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2023543) (lf 9298276037806919712880))) (node (node (node (lf 1122313) (lf 6272640657369000624136) (lf 1122313) (lf 1122313)) (node (lf 792729753094504590) (lf 11006148628) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854716114) (lf 8560181056392919564330) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061708849987774)) (node (node (lf 6420178585566483398790) (lf 9395404812) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819325099) (lf 945840589646282774) (lf 12819325099) (lf 12819325099)) (node (lf 16980353243) (lf 127556905664586) (lf 16980353243) (lf 16980353243)) (lf 3342661)) (node (node (lf 103914386186381) (lf 693632409685622798) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167279687) (lf 16509747222) (lf 179226167279687) (lf 179226167279687)) (lf 1925227) (lf 9371900831738748370960)) (node (node (lf 101716168335525) (lf 7748515294555805351950) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989769924) (lf 9002776810074652622884) (lf 990906280989769924) (lf 990906280989769924)) (lf 135805189939383) (lf 630578716099051528))) (node (node (node (lf 10403029131) (lf 7453367386077380771848) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 945849385739436052) (lf 16174686377) (lf 16174686377)) (node (lf 999917878962176198) (lf 9003056036550084984874) (lf 999917878962176198) (lf 999917878962176198)) (lf 3178761)) (node (node (lf 114908697043081) (lf 1125976880844029964) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091061) (lf 1125990074983677974) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 137453047332946) (lf 17114587351) (lf 17114587351)) (lf 3408225)) (node (node (lf 270367) (lf 765690004797308942) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 9076545766473557393434) (lf 40136939708425) (lf 40136939708425)) (lf 1648386740367212590) (lf 6420241642551826022428)) (node (node (lf 8560118005452542083208) (lf 9224281842053018107918) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 122609439662223) (lf 115459727441956) (lf 122609439662223) (lf 122609439662223)) (lf 136904835801273) (lf 78074452492296))) (node (node (node (lf 112711552835723) (lf 9002956938666584981512) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 1044943972181000212) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 8560199085085080240196) (lf 16711884953) (lf 16711884953)) (lf 3490079)) (node (node (lf 3691192343) (lf 93467883945996) (lf 3691192343) (lf 3691192343)) (node (lf 17114325151) (lf 1107978974740693014) (lf 17114325151) (lf 17114325151)) (lf 1892581) (lf 3260783)) (node (node (lf 125906229502117) (lf 8559982882616152113166) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 9224254827052323602458) (lf 128106595131529) (lf 128106595131529)) (lf 66528306159669) (lf 8043564137036567134252)) (node (node (lf 1053944579064422538) (lf 84664140349460) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948557) (lf 9076563787469136674854) (lf 16174948557) (lf 16174948557)) (lf 114248139087094465260372026) (lf 1125974681820758024)))) (node (node (node (node (lf 13221568645) (lf 9076491713382424199176) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 1044919782924828692) (lf 4228243499) (lf 4228243499)) (node (lf 64327403610181) (lf 9224471006431507546150) (lf 64327403610181) (lf 64327403610181)) (lf 1153060609606779068)) (node (node (lf 43433863667727) (lf 9002650696090946486284) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 16375513108) (lf 12416524441) (lf 12416524441)) (node (lf 138003407790235) (lf 111063962566726) (lf 138003407790235) (lf 138003407790235)) (lf 3506477)) (node (node (lf 6107389979) (lf 9002956940865608237068) (lf 6107389979) (lf 6107389979)) (node (lf 112713432342661) (lf 1107996566926999574) (lf 112713432342661) (lf 112713432342661)) (lf 1108013067185733798) (lf 3342715)) (node (node (lf 1035927981128999046) (lf 9076545759876487626766) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058124478159274122) (lf 6272640672762163413028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826975260727) (lf 1318932))) (node (node (node (lf 1188989886728962057) (lf 91268592222216) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288703017) (lf 882796790993436692) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 7748542331546732412970) (lf 65426781003847) (lf 65426781003847)) (lf 1056881)) (node (node (lf 7600842271574581174406) (lf 693631310174011404) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550758555) (lf 1107970178647539734) (lf 12550758555) (lf 12550758555)) (node (lf 14832803997) (lf 134153975529546) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 990895282853224602) (lf 882783596853755918) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118210990497927) (lf 1126035154961088534) (lf 118210990497927) (lf 118210990497927)) (lf 8255266891) (lf 6420178589958019465240)) (node (node (lf 128104984289447) (lf 9076680867865308987406) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 7453367401470543560740) (lf 1695823) (lf 1695823)) (lf 1117028512710705334) (lf 8559919828922833928200))) (node (node (node (lf 11476787339) (lf 9076680864566774104072) (lf 11476787339) (lf 11476787339)) (node (lf 12483739828) (lf 1107978974740693012) (lf 12483739828) (lf 12483739828)) (node (lf 1108007568553951430) (lf 135251339690026) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293453)) (node (node (lf 7674638256168252850312) (lf 84671790792716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341807) (lf 1044926379994693654) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 137454523727976) (lf 17114587295) (lf 17114587295)) (lf 3162467)) (node (node (lf 1319071) (lf 945833992576483342) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 7748398207562563272730) (lf 114912455614661) (lf 114912455614661)) (lf 13577380161131920359472) (lf 7600842271570151194654)) (node (node (lf 32438747504683) (lf 9076743918260092289038) (lf 32438747504683) (lf 32438747504683)) (node (lf 999913480378728590) (lf 9224416962136467374116) (lf 999913480378728590) (lf 999913480378728590)) (lf 9445854496202495295672) (lf 74768267247624))) (node (node (node (lf 112710479126669) (lf 9003056017858387312648) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 1126008766681628692) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 9224281871739832057924) (lf 67626072694859) (lf 67626072694859)) (lf 3227941)) (node (node (lf 5838725143) (lf 7305793435686459179020) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 945863679390810134) (lf 1564857) (lf 1564857)) (lf 1892547) (lf 3375473)) (node (node (lf 1026919682362613892) (lf 9224065669270903930894) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7969930299079227113608) (lf 9076689881661633511450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13724918087124272185396) (lf 9371846805035894243374)) (node (node (lf 11068316686594672459788) (lf 107756703105044) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948497) (lf 107763280150566) (lf 16174948497) (lf 16174948497)) (lf 140204578791643) (lf 765686706262425608)))) (node (node (node (node (lf 882795696314450053) (lf 7231862342004387381256) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318524510351) (lf 1125984577425457172) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311307530437) (lf 7748515309948968140842) (lf 119311307530437) (lf 119311307530437)) (lf 8523833439)) (node (node (lf 96216999387275) (lf 693631310173995020) (lf 96216999387275) (lf 96216999387275)) (node (lf 67624059232283) (lf 1126034055449444372) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224362949183415074970) (lf 9224317901636362715206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408193)) (node (node (lf 120409073901723) (lf 9224416948942327840780) (lf 120409073901723) (lf 120409073901723)) (node (lf 7822338331541218279556) (lf 1098993765584617494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500509225) (lf 3383707)) (node (node (lf 31338833174565) (lf 7453250295785603809294) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 91270471270436) (lf 42336231399437) (lf 42336231399437)) (lf 13798705064518622036022) (lf 90162369667094))) (node (node (node (lf 110510650499205) (lf 7453250292487068925960) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702701) (lf 1044926379994693652) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 9076707904856236048426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105585)) (node (node (lf 82209907429036952849055752) (lf 882782497342144524) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 882795691481792534) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 9224471026222716846154) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 17044242358287) (lf 1044913185855012878) (lf 17044242358287) (lf 17044242358287)) (node (lf 7896134315035445444742) (lf 7748371185964799000602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846250155) (lf 7600842268271616311320)) (node (node (lf 97318121808009) (lf 9002902898769591320590) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214671) (lf 9224254832549881741348) (lf 5302214671) (lf 5302214671)) (lf 66528440393817) (lf 639585915353808904))) (node (node (node (lf 13624500363) (lf 9224263824355973709832) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 945863679390810132) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 9224480015829785559082) (lf 14564384969) (lf 14564384969)) (lf 3326223)) (node (node (lf 679957) (lf 6125057699778824273932) (lf 679957) (lf 679957)) (node (lf 12819325103) (lf 1125991174495322134) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 137455329034356) (lf 1827025) (lf 1827025)) (lf 3309923)) (node (node (lf 1351717) (lf 1107963581577740302) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 9076563780872066908186) (lf 128107132035271) (lf 128107132035271)) (lf 140753663295664) (lf 7822347315643144585246)) (node (node (lf 102816082665643) (lf 9076842997451894620174) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 9224480012531250675748) (lf 7583965263) (lf 7583965263)) (lf 69827377979451) (lf 882780298318872584))) (node (node (node (lf 112711552835717) (lf 9076897037348888281096) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 1098989367538040852) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733439179) (lf 9076743947946906239044) (lf 121510733439179) (lf 121510733439179)) (lf 3211559)) (node (node (lf 84628054252200188107194376) (lf 9224254819355742208012) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 1107993268392067094) (lf 1515697) (lf 1515697)) (lf 15638241477) (lf 3178869)) (node (node (lf 1324087980348211239) (lf 7305649321597894688782) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246156383649867) (lf 115459056353306) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 139104664461493) (lf 9150512897748741242926)) (node (node (lf 95119232770189) (lf 127550328324116) (lf 95119232770189) (lf 95119232770189)) (node (lf 7718215763) (lf 8560199068592405823526) (lf 7718215763) (lf 7718215763)) (lf 1144052860663447770) (lf 945830694041600008))))) (node (node (node (node (node (lf 1597573) (lf 1125974681820774408) (lf 1597573) (lf 1597573)) (node (lf 846773498580123788) (lf 738675003700232212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 981902380739748034) (lf 115459861659686) (lf 981902380739748034) (lf 981902380739748034)) (lf 2072701)) (node (node (lf 7527046286980976582794) (lf 5682236762817187397644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639157) (lf 1098993765584617492) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356819) (lf 134153572876356) (lf 138003676356819) (lf 138003676356819)) (lf 3162411)) (node (node (lf 1269787) (lf 8560199054298754662412) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 13288128534) (lf 1728707) (lf 1728707)) (lf 1099005867796758692) (lf 3309943)) (node (node (lf 127005338443943) (lf 9076536752677232869390) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813212455051) (lf 9003056027753991962650) (lf 113813212455051) (lf 113813212455051)) (lf 1135043461982617780) (lf 9371873840927309676616))) (node (node (node (lf 13355835527) (lf 9002749773083725561864) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 909817289648668692) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771141) (lf 9224254835848416624682) (lf 134704738771141) (lf 134704738771141)) (lf 1153061709118619870)) (node (node (lf 96217938911367) (lf 909804095509004300) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685107355) (lf 882790193923571734) (lf 12685107355) (lf 12685107355)) (node (lf 8389369885) (lf 115462277578826) (lf 8389369885) (lf 8389369885)) (lf 3195205)) (node (node (lf 981886983952621706) (lf 9224470992137856385036) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 47834058006599) (lf 1108013059601661974) (lf 47834058006599) (lf 47834058006599)) (lf 9150634525732254580904) (lf 7600842263873569800208)) (node (node (lf 57727112224777) (lf 9224137726864941989902) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 7453250307880231714852) (lf 121509793849485) (lf 121509793849485)) (lf 136905775308983) (lf 909818389160312865))) (node (node (node (lf 7379454317793767399558) (lf 9076563770976462258184) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686289) (lf 882798990016725012) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068499) (lf 9076743933653255077930) (lf 135804653068499) (lf 135804653068499)) (lf 3350935)) (node (node (lf 114908697059465) (lf 9395421196) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 11006148630) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 9224416987425234813010) (lf 17114587355) (lf 17114587355)) (lf 3424599)) (node (node (lf 999903581619609754) (lf 693632409685639182) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120453701) (lf 7231871359099246788634) (lf 44535120453701) (lf 44535120453701)) (lf 7583948847) (lf 6862900449926877265948)) (node (node (lf 6789194545579406164104) (lf 111060204470286) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439695047) (lf 9002920925262728740900) (lf 122609439695047) (lf 122609439695047)) (lf 136905775325369) (lf 7453124191697502322696))) (node (node (node (lf 1207006484530167821) (lf 9224281838754483224584) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16443220149) (lf 1126007667169984532) (lf 16443220149) (lf 16443220149)) (node (lf 14564368537) (lf 9076689904751377694788) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 5704687637) (lf 9002758782482003574796) (lf 5704687637) (lf 5704687637)) (node (lf 17114325175) (lf 1044928579017981974) (lf 17114325175) (lf 17114325175)) (lf 9445732885817342951584) (lf 3342697)) (node (node (lf 99517145063557) (lf 7231817309306648477710) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 107762474844186) (lf 114912455598217) (lf 114912455598217)) (lf 7986896979) (lf 9150368779262130241576)) (node (node (lf 1053944579064430763) (lf 9076897040647423164430) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16174948559) (lf 8560054953404329705510) (lf 16174948559) (lf 16174948559)) (lf 114248139091603013227069530) (lf 9126969352)))) (node (node (node (node (lf 106661890015364) (lf 8559982879317617229832) (lf 106661890015364) (lf 106661890015364)) (node (lf 3288719403) (lf 891797393312530452) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 135251071254566) (lf 1744981) (lf 1744981)) (lf 139105067245757)) (node (node (lf 25840603766799) (lf 7748272099076415275020) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 1099005860212703252) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855819) (lf 9224471022924181962820) (lf 138003407855819) (lf 138003407855819)) (lf 3326251)) (node (node (lf 6107144219) (lf 9224281840953506480140) (lf 6107144219) (lf 6107144219)) (node (lf 178126521434181) (lf 1044946171204288534) (lf 178126521434181) (lf 178126521434181)) (lf 16577781959) (lf 3244411)) (node (node (lf 819750800968704134) (lf 7305658328797149446158) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8043708269824413548682) (lf 137449289236506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69827109511283) (lf 747674506507853836))) (node (node (node (lf 40133852274697) (lf 7231871349203642138632) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780697969082510) (lf 1107975676205760532) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1098999269854716100) (lf 108863060230186) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056895)) (node (node (lf 7600770206283894702214) (lf 1098955282677137420) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819325083) (lf 1044919782924828694) (lf 12819325083) (lf 12819325083)) (node (lf 14832853149) (lf 9003056054142271029322) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 121506572230797) (lf 738668406630416398) (lf 121506572230797) (lf 121506572230797)) (node (lf 179226167328839) (lf 16778215446) (lf 179226167328839) (lf 179226167328839)) (lf 1007723) (lf 8043483061248158040088)) (node (node (lf 92919941079177) (lf 8560172033800502018062) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 9076563786369625047076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144050661371723990) (lf 5682227753418909384712))) (node (node (node (lf 11476770955) (lf 7748515291257270468616) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 1044928579017981972) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621101266) (lf 9076843012845057409066) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211529)) (node (node (lf 114910844559497) (lf 7305604284502109274124) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684992669) (lf 765703198936973334) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 9224480037820018114642) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 270365) (lf 882783596853772302) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 9224119719063502241818) (lf 57729259986953) (lf 57729259986953)) (lf 1648379043382935598) (lf 7600842270470639566876)) (node (node (lf 8560118009301034123400) (lf 8560235084195285319694) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 999913480378728646) (lf 9224317882944665042980) (lf 999913480378728646) (lf 999913480378728646)) (lf 9445854497302812360920) (lf 9002650693891923230728))) (node (node (node (lf 95117487743109) (lf 9076743914961557405704) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633159703) (lf 13288128532) (lf 65424633159703) (lf 65424633159703)) (node (lf 9150562459341049888920) (lf 111063828348996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3522847)) (node (node (lf 5838675991) (lf 9002776796880513089548) (lf 5838675991) (lf 5838675991)) (node (lf 9371806279240076607646) (lf 1125993373518610454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1925349) (lf 3285391)) (node (node (lf 810742502202318980) (lf 84671925010446) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107132035209) (lf 7748524308352129875994) (lf 128107132035209) (lf 128107132035209)) (lf 64329148440629) (lf 7896134299634698403884)) (node (node (lf 1417261) (lf 90162369576980) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 9224137740059081523238) (lf 14027432081) (lf 14027432081)) (lf 140204713140459) (lf 693629111150755848)))) (node (node (node (node (lf 11074117765) (lf 9224065665972369047560) (lf 11074117765) (lf 11074117765)) (node (lf 3154468879) (lf 10334978068) (lf 3154468879) (lf 3154468879)) (node (lf 48933972254741) (lf 9224480013630762303526) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609204125884)) (node (node (lf 1215997190170869775) (lf 9076437672385918910476) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622825) (lf 16509747220) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 8560235114981610897478) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473723)) (node (node (lf 102815008792731) (lf 9076743917160580661260) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377215173) (lf 1126010965704917014) (lf 125908377215173) (lf 125908377215173)) (lf 1908841) (lf 3391869)) (node (node (lf 1035927981531652230) (lf 9224119712466432475150) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 7231871364596804927524) (lf 1679437) (lf 1679437)) (lf 65428660084791) (lf 2105364))) (node (node (node (lf 92918464454791) (lf 9002758780282980319240) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288702993) (lf 891803990382395412) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 8560199070791429079082) (lf 47834326425623) (lf 47834326425623)) (lf 2105599)) (node (node (lf 7600842271574514024582) (lf 738667307118805004) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16845856939) (lf 1125984577425457174) (lf 16845856939) (lf 16845856939)) (node (lf 16980353229) (lf 135253487173706) (lf 16980353229) (lf 16980353229)) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 891790796242714638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 6125057707475405668378) (lf 127008023109831) (lf 127008023109831)) (lf 8255266859) (lf 6715326495137909162008)) (node (node (lf 101716168335497) (lf 9224254820455253835790) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214727) (lf 8560172045895129923620) (lf 5302214727) (lf 5302214727)) (lf 1144050110474928310) (lf 76974940848136))) (node (node (node (lf 13624270987) (lf 9224254817156718952456) (lf 13624270987) (lf 13624270987)) (node (lf 1491124) (lf 1125993373518610452) (lf 1491124) (lf 1491124)) (node (lf 5973385241) (lf 137450362978346) (lf 5973385241) (lf 5973385241)) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 9002704739286475030540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341791) (lf 11140382742) (lf 4228341791) (lf 4228341791)) (node (lf 106390194915959185433296928) (lf 9076897090125446414440) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195235)) (node (node (lf 1319069) (lf 1044913185855029262) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 8560054946807259938842) (lf 119310502125765) (lf 119310502125765)) (lf 132506789224625) (lf 7822203200455068467230)) (node (node (lf 1342130966160048171) (lf 9224317870850037137422) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 999913480378695822) (lf 137449960325156) (lf 999913480378695822) (lf 999913480378695822)) (lf 2056315) (lf 738665108095533064))) (node (node (node (lf 112711552868493) (lf 9076842994153359736840) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292327) (lf 945866977925742612) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 8560235113882099269700) (lf 50033349713947) (lf 50033349713947)) (lf 3309861)) (node (node (lf 5838921751) (lf 7453367388276404027404) (lf 5838921751) (lf 5838921751)) (node (lf 1564849) (lf 1044942872669356054) (lf 1564849) (lf 1564849)) (lf 1925315) (lf 3457393)) (node (node (lf 1026919682631049348) (lf 6125057700878335901710) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8560262142083443769480) (lf 9224263834251578359834) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13724936101522781667380) (lf 7822347324439237607470)) (node (node (lf 97318390292645) (lf 108856348950548) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 9076680881059448520742) (lf 1728595) (lf 1728595)) (lf 140204578791611) (lf 882780298318888968)))) (node (node (node (node (lf 9597689991) (lf 7305649318299359805448) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 747687700647411732) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771155) (lf 8560172049193664806954) (lf 134704738771155) (lf 134704738771155)) (lf 8523833407)) (node (node (lf 113809185431691) (lf 738667307118788620) (lf 113809185431691) (lf 113809185431691)) (node (lf 67624193450027) (lf 1126035154961088532) (lf 67624193450027) (lf 67624193450027)) (node (lf 9224371956382669815962) (lf 9076843028238220197958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473729)) (node (node (lf 837756402579759242) (lf 134149814779916) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8412634141899923931268) (lf 1108000964973576214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621361843598065704) (lf 5829855753602429288464)) (node (node (lf 22542605918217) (lf 7748398200965493506062) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 9076545771971115532324) (lf 114912724082885) (lf 114912724082885)) (lf 13798732086116386258998) (lf 90168610816022))) (node (node (node (lf 6198790635083801870468) (lf 7748398197666958622728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702697) (lf 11140382740) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 9224281857446180896810) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 79724190736521) (lf 891789696731103244) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 891802890870751254) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 9224480033421971603530) (lf 6376087583) (lf 6376087583)) (lf 3244363)) (node (node (lf 34636696838159) (lf 9529622542) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486430125394151096454) (lf 90170288537626) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15772246187) (lf 7895990173451506008088)) (node (node (lf 128104984289445) (lf 9076689875064563744782) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181903) (lf 108862657576996) (lf 5302181903) (lf 5302181903)) (lf 136905775554793) (lf 6051171642093026263048))) (node (node (node (lf 1155085) (lf 8560199052099731406856) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1044942872669356052) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 7748524331441874059332) (lf 16711885015) (lf 16711885015)) (lf 3440913)) (node (node (lf 221207) (lf 6272631652368769122316) (lf 221207) (lf 221207)) (node (lf 12819325087) (lf 882798990016725014) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 137455463252086) (lf 1810649) (lf 1810649)) (lf 3342691)) (node (node (lf 160531650773029) (lf 1125977980355657742) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912455614601) (lf 9224137733462011756570) (lf 114912455614601) (lf 114912455614601)) (lf 7986913395) (lf 6420241649148895789096)) (node (node (lf 96218878664843) (lf 9224416950041839468558) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436416017) (lf 7231889380094826070054) (lf 5436416017) (lf 5436416017)) (lf 69827243696219) (lf 891787497707831304))) (node (node (node (lf 112711552966797) (lf 9224470989938833129480) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 1107996566926999572) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003542139091) (lf 9224317900536851087428) (lf 138003542139091) (lf 138003542139091)) (lf 3227943)) (node (node (lf 101165808427144) (lf 108861046964236) (lf 101165808427144) (lf 101165808427144)) (node (lf 9445588753034933305504) (lf 1126007667169984534) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 15638241445) (lf 3195253)) (node (node (lf 161631296618535) (lf 7453223274187839537166) (lf 161631296618535) (lf 161631296618535)) (node (lf 1486246157188956235) (lf 9002956948562189631514) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 139104664330421) (lf 9298086850338686091310)) (node (node (lf 97318390243469) (lf 180244) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 111061815083046) (lf 6107619411) (lf 6107619411)) (lf 1144052860663447738) (lf 1044909887320145928))))) (node (node (node (node (node (lf 1138823) (lf 6272586614173472079880) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 747682203089190932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117661972979906) (lf 127554489745446) (lf 117661972979906) (lf 117661972979906)) (lf 68727732084829)) (node (node (lf 7527046286980775231620) (lf 6272532573176966791180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639145) (lf 1108000964973576212) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066907) (lf 135253084520516) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 2080612379) (lf 111060070252556) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 1098987168514752534) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3449251)) (node (node (lf 127005875314855) (lf 9224110705267177717774) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314784459) (lf 9076843004048964386842) (lf 129207314784459) (lf 129207314784459)) (lf 1117027413064843444) (lf 9372026963314640552008))) (node (node (node (lf 13356032135) (lf 9076536749378697986056) (lf 13356032135) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 945846087204503572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134705007206597) (lf 7453376411968333201450) (lf 134705007206597) (lf 134705007206597)) (lf 1153061709118619838)) (node (node (lf 113810124955783) (lf 945832893064839180) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845873339) (lf 891797393312530454) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 9076743951245441122378) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 1286173) (lf 9224479999337111142412) (lf 1286173) (lf 1286173)) (node (lf 1468220762757857351) (lf 1126027458379579414) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9150666052579047833768) (lf 7822203192758487072784)) (node (node (lf 57728185999369) (lf 7305793436785970806798) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 8560054952304818077732) (lf 114912724033677) (lf 114912724033677)) (lf 140204310323415) (lf 5239505895649074839560))) (node (node (node (lf 7379454317793767399556) (lf 9224137723566407106568) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686381) (lf 891806189405683732) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164807) (lf 9224317886243199926314) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 114910844559503) (lf 1098955282677153804) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058221) (lf 1098968476816801814) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 134154512400466) (lf 14967070879) (lf 14967070879)) (lf 3539291)) (node (node (lf 8191210140627843104910) (lf 738668406630432782) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 48933166964805) (lf 7305658335394219212826) (lf 48933166964805) (lf 48933166964805)) (lf 8523472943) (lf 7600770212876601507868)) (node (node (lf 8560118009301034123428) (lf 9002920913168100835342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113813078204559) (lf 9076707901557701165092) (lf 113813078204559) (lf 113813078204559)) (lf 136905641238745) (lf 7748272096877392019464))) (node (node (node (lf 95117487743115) (lf 8560235080896750436360) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443154597) (lf 909835981346619412) (lf 16443154597) (lf 16443154597)) (node (lf 16711885001) (lf 9224263857341322543172) (lf 16711885001) (lf 16711885001)) (lf 3359007)) (node (node (lf 46732801155093) (lf 9224119711366920847372) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226783) (lf 11408850966) (lf 12819226783) (lf 12819226783)) (lf 942187) (lf 3211631)) (node (node (lf 125906229469349) (lf 7305604285601620901902) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906181) (lf 9002893898167406329882) (lf 128107668906181) (lf 128107668906181)) (lf 8255332435) (lf 9371729708147047514152)) (node (node (lf 1053937981860438154) (lf 9224470993237368012814) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448465) (lf 93469628776486) (lf 14027448465) (lf 14027448465)) (lf 114248139091603013227069498) (lf 1098953083653881864)))) (node (node (node (node (lf 9463472261) (lf 84671522357256) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 909811792090447892) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 137450094542886) (lf 64327135158341) (lf 64327135158341)) (lf 1153060609606975708)) (node (node (lf 43432789811215) (lf 8559928838321111941132) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 1108013059601661972) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 9224480030123436720196) (lf 120410684874907) (lf 120410684874907)) (lf 3375405)) (node (node (lf 3959676955) (lf 8560235083095773691916) (lf 3959676955) (lf 3959676955)) (node (lf 178126521466949) (lf 13556596758) (lf 178126521466949) (lf 178126521466949)) (lf 16577781927) (lf 3277179)) (node (node (lf 1035927981531660455) (lf 7453232281387094294542) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634004080183119200394) (lf 9224470999834437779482) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528440377399) (lf 747674512614801420))) (node (node (node (lf 40134926016521) (lf 7453232278088559411208) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780697969049742) (lf 1125990074983677972) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 9002902914162754109482) (lf 1761367) (lf 1761367)) (lf 1056893)) (node (node (lf 7600842263877932630150) (lf 1107962482066096140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845889723) (lf 10334978070) (lf 16845889723) (lf 16845889723)) (node (lf 14832804045) (lf 9076843030437243453514) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 121508719730843) (lf 747675606019375118) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393167559) (lf 1108019656671526934) (lf 118211393167559) (lf 118211393167559)) (lf 876619) (lf 9297861658262689251352)) (node (node (lf 128104447402149) (lf 107761669537806) (lf 128104447402149) (lf 128104447402149)) (node (lf 990906280989769868) (lf 9224137738959569895460) (lf 990906280989769868) (lf 990906280989769868)) (lf 1144050661371723958) (lf 7305541231908302716936))) (node (node (node (lf 13624254603) (lf 8560172030501967134728) (lf 13624254603) (lf 13624254603)) (node (lf 8855234388183685070992) (lf 11408850964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108004270019068102) (lf 9224416965435002257450) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293449)) (node (node (lf 7674566190327676371080) (lf 7748326142271943819276) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091053) (lf 882796790993436694) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 134155988795496) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 270361) (lf 891790796242731022) (lf 270361) (lf 270361)) (node (lf 57730333745221) (lf 7231889373497756303386) (lf 57730333745221) (lf 57730333745221)) (lf 1648386739964330030) (lf 7600896313666168111132)) (node (node (lf 8560118009301034107016) (lf 115458251046926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8191291231262545068174) (lf 127554355527716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445854497302812229816) (lf 9076437670186895654920))) (node (node (node (lf 112709673787525) (lf 9224317867551502254088) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639143) (lf 1098987168514752532) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 9002920942854914785348) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 47830836387863) (lf 9076563773175485513740) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 891820483057057814) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1876163) (lf 3309935)) (node (node (lf 1026919682631073957) (lf 9002704740385986658318) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107668906121) (lf 108861986488346) (lf 128107668906121) (lf 128107668906121)) (lf 66528305913909) (lf 7600959373956556062766)) (node (node (lf 33538124898341) (lf 91262015422484) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948553) (lf 7453367402570055188518) (lf 16174948553) (lf 16174948553)) (lf 140204713140411) (lf 738665108095549448)))) (node (node (node (node (lf 13221601413) (lf 6125057697579801018376) (lf 13221601413) (lf 13221601413)) (node (lf 3154436111) (lf 1098962979258581012) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 7305793452179133595690) (lf 64327135043605) (lf 64327135043605)) (lf 2089087)) (node (node (lf 1216014783430656015) (lf 9224011624975863758860) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622809) (lf 16778215444) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 115462009143366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506491)) (node (node (lf 120407194837147) (lf 9224317869750525509644) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289221) (lf 1044950569250865174) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642313) (lf 3416479)) (node (node (lf 1384489) (lf 7231889366900686536718) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 7305658340891777351716) (lf 44535388921925) (lf 44535388921925)) (lf 13798732086666477846614) (lf 135247849332756))) (node (node (node (lf 110510650499207) (lf 7231889363602151653384) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703081) (lf 909818389160312852) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 111062083518506) (lf 65426781003799) (lf 65426781003799)) (lf 2105597)) (node (node (lf 1187857) (lf 747674506507763724) (lf 1187857) (lf 1187857)) (node (lf 16845856923) (lf 747687700647411734) (lf 16845856923) (lf 16845856923)) (node (lf 14832738461) (lf 137452510462026) (lf 14832738461) (lf 14832738461)) (lf 3342663)) (node (node (lf 990895282853224588) (lf 909805195020632078) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393151111) (lf 6272631660065350516762) (lf 118211393151111) (lf 118211393151111)) (lf 7181262891) (lf 7600770210677578252312)) (node (node (lf 128105521160359) (lf 8560181040999756775438) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435743043599) (lf 9002893903664964468772) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 9224002615577585745928))) (node (node (node (lf 11476885643) (lf 7453376393276635529224) (lf 11476885643) (lf 11476885643)) (node (lf 1523892) (lf 891820483057057812) (lf 1523892) (lf 1523892)) (node (lf 5973286937) (lf 9076897056040585953322) (lf 5973286937) (lf 5973286937)) (lf 3244303)) (node (node (lf 188437) (lf 9076491715581447454732) (lf 188437) (lf 188437)) (node (lf 8523341855) (lf 1098969576328445974) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 9224471042715391262824) (lf 1827037) (lf 1827037)) (lf 3228003)) (node (node (lf 1319065) (lf 9529638926) (lf 1319065) (lf 1319065)) (node (lf 128106595147973) (lf 93468823470106) (lf 128106595147973) (lf 128106595147973)) (lf 140753663492304) (lf 9371729702649489375262)) (node (node (lf 1342130966965354539) (lf 127552879132686) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 999912930287337614) (lf 9076897052742051069988) (lf 999912930287337614) (lf 999912930287337614)) (lf 69827377979507) (lf 747672307484491784))) (node (node (node (lf 95118293049477) (lf 9224416946743304585224) (lf 95118293049477) (lf 95118293049477)) (node (lf 16577454263) (lf 1044946171204288532) (lf 16577454263) (lf 16577454263)) (node (lf 67626072629275) (lf 115461874925636) (lf 67626072629275) (lf 67626072629275)) (lf 3326245)) (node (node (lf 13745439023113) (lf 7748515293456293724172) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 13153894422) (lf 1548473) (lf 1548473)) (lf 128658297356482) (lf 3482023)) (node (node (lf 1368103) (lf 6272631653468280750094) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 9224281848650087874586) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136905641074869) (lf 7896134300734210031662)) (node (node (lf 97318390292621) (lf 111055640641556) (lf 97318390292621) (lf 97318390292621)) (node (lf 63227757764691) (lf 9224254833649393369126) (lf 63227757764691) (lf 63227757764691)) (lf 140204578660539) (lf 891787497707847688)))) (node (node (node (node (lf 11208302727) (lf 7453223270889304653832) (lf 11208302727) (lf 11208302727)) (node (lf 105015105904807) (lf 765702099425329172) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510330785989) (lf 107763548586026) (lf 121510330785989) (lf 121510330785989)) (lf 8523800639)) (node (node (lf 113809185431687) (lf 747674506507747340) (lf 113809185431687) (lf 113809185431687)) (node (lf 67623924883483) (lf 738675003700232214) (lf 67623924883483) (lf 67623924883483)) (node (lf 1810525) (lf 135253218738246) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 981871590655615114) (lf 135249326424076) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670170696942895236) (lf 1126015363751493654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150666052579048063176) (lf 6420151563962208682000)) (node (node (lf 57727112241189) (lf 8560054940210190172174) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 9224119724561060380708) (lf 114912724082829) (lf 114912724082829)) (lf 140204444672215) (lf 91268122460182))) (node (node (node (lf 7379382255801213173892) (lf 8560054936911655288840) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702673) (lf 1098969576328445972) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415315) (lf 8560235099588448108586) (lf 135804250415315) (lf 135804250415315)) (lf 3219847)) (node (node (lf 97316511015053) (lf 909804095509020684) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107381) (lf 909817289648668694) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 127557442535506) (lf 8523603999) (lf 8523603999)) (lf 3293515)) (node (node (lf 86441664369572614550798358) (lf 1098956382188765198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486466154191170060422) (lf 9076536759274302636058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 137454725709994) (lf 9371729699350954491928)) (node (node (lf 101716168319113) (lf 9224263827654508593166) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 9224263839749136498724) (lf 114912858300615) (lf 114912858300615)) (lf 136905775554777) (lf 6272532570977943535624))) (node (node (node (lf 24740957921293) (lf 111059801817096) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622757) (lf 13153894420) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 8560181070686570725444) (lf 14564384921) (lf 14564384921)) (lf 3457297)) (node (node (lf 679959) (lf 9224110704167666089996) (lf 679959) (lf 679959)) (node (lf 17114325179) (lf 891806189405683734) (lf 17114325179) (lf 17114325179)) (lf 1810641) (lf 3178857)) (node (node (lf 160532187643941) (lf 6051225688587089690638) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107668906183) (lf 7305793443383040573466) (lf 128107668906183) (lf 128107668906183)) (lf 8255348851) (lf 7379481348182792060968)) (node (node (lf 102816082649227) (lf 134149948997646) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 7305676356389798494246) (lf 7583965201) (lf 7583965201)) (lf 69827243696187) (lf 909801896485748744))) (node (node (node (lf 6346382602072256233604) (lf 9224479997138087886856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515577) (lf 1126010965704917012) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 127556503011396) (lf 121510733439131) (lf 121510733439131)) (lf 3260711)) (node (node (lf 118757994471560) (lf 9002902897670079692812) (lf 118757994471560) (lf 118757994471560)) (node (lf 1614019) (lf 909835981346619414) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3211639)) (node (node (lf 161631833489447) (lf 8560027918612425900046) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486246157188972619) (lf 9076743924857162055706) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 134705544077493) (lf 9371873826633658515502)) (node (node (lf 103915460010125) (lf 134148203397140) (lf 103915460010125) (lf 103915460010125)) (node (lf 7718232147) (lf 9002920926362240368678) (lf 7718232147) (lf 7718232147)) (lf 1144052860663316666) (lf 9126985736))))))
set_option maxRecDepth 524288 in
private def p33447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc32730c52f06f51c46388840a9cbf09a412b4e5d8d5e19c272dc1ed03d13966337815c8da71b4c2744df180a637c2680c057056607aa321c64306fe11bc680840b860a102a72bc52f1a651c462378d328d7f17ac38886be9a0310bc6804e559a3a0dfa729c22100460652351c6ad0e121a8a6e6cdcd065139466e5830a9c9f014c05a4e4d801e36c2184c3490611392e135842f1c21392604c865b8d32196a723cd790301196636486589c8b10e41964d57803e355a721c5b90b3539060d1817e9c7f123c1c947038a5e0dfa376c6ed0e051c3e376870e9c7b00840064e3b803e003271cc32d1c6f1abc3434e3580da08226ddc1610cdf13a46dd866e9c670cb42a68e318e021ac2717c01902e138b670f86b08e031c043744e2b8a5a158c30c870c9c5333a43524e278ac618642f54e259b7a0c3a711c4771a6533ee299847706fd1c362f58cfb0e1938862968d009c3f1c04374854e9c3b14c46794e1b8d120cb2389c2111c1d1a3634685eb0d321c4a36cc6d909d138666a3817e9c2f0a6412c4e158c32153a709c6bb0a9e1b9e38586e69c2335840c04e0f9a8e060236ec6dd09d11b5636a84e899ff00540b8478589e613ac00b831c8f0708540ea476f842a076232ec349061515e60d681708a8713a467f8328808f1dbc3c285430f05011602380010089017e016823500be1972271c57909ed04de27184dd059204da706c24501a1382e69686ee9c1313143154e0785a2184a6cdc3e11b3538161f484a909c9380e1f880d09c03055409b41db83b636926ffc2450409377600984fb1bb937ee1448dfa8cdb135c26d83ae8c93116c26483e309c911e609f84790c9219b26fec04f071937ee22f81009bf3007406181bb008137de10481e29beb1a0c0bf4df3875e0c6a6f8c22103d519961ab86648deb1bd41864def809a0032330c6cf0cc137b627c8deb8a0e13da6f4c30100260d6418e4dd78a120dda34ec3590085146628c82830d3a154a692c4ff09ed1c6e0288d248d471a8c187431f8a060c7a379c0550019199627d851e8cbb053c07d80bb0cca1c1c32e46c780aa375a32fc4d50cca1c1c36646478c8e197a324c6490d8d199e379871b0ccd379e02d800c8dff1c2c37f406780ce00326f2c5010b05378e027800c9bc314040b94ddf84fa09526eec36b063937066e0815e9a0f014c6834ddb801e00326ecccff09d134e62748d3906f5375e011800c8deb37040ae45298c8e1bd2293c52909d6149a6eac1c102e1374e02c800c80d701ac0064dd189f216026e7c32b1b9b0c346e5cd150d591c5e11c83df0aa51c5638b87149b9333d40eb4dc79b8a0c3a31ec63d0cde05826e2c6ab0cee05826e1cd6702fd370633a86a98d921aa26dfc51109ed36f627486a31b771c243694db98566094a6dbc057001936d615b82589b6701440924db180960032698c39b1a61357e33c864b8e12192a341c6831abe0caa6d7c051001936b612e816086830c041a04da387d2368a6d5c04b010536860aa84ad1b4136a60aa82c305b20bf224ac4070929369e048808f0e65369611d82049b470c441b94da1898613926cfc4610855365617f83e3098636746ca84e5070211841904d9d894e12a41904d9b87020f3a39bc737011a1cea34dc69b05dd36561f18d9509c936661c083ae9b2f0bfc18f416382c6073a6cac355079d364e29f84f69b23012c03f46d18c921b42348c7170d211b0e38b86c28e331c6c38c4d8f89f60c7a6c6c2af04ea09626c5c53b09ed362628584f69b0f0b1c12182fc9b0b140c1d540fd82ae03f26c1c46107d20c441bb4d81896a18526bfc537149d040e0ab81028287054c16e81428cab195438586ba8e231b24388467b89d219ec0be4d7d8132195c3584d7b99d21aea6bcc0991aef19f432bc7010cad35d6181853d07251bde29d82b503d50ce618083388d3b0bbc37a86f70d3935ce380870c9ae30bfc1ab83389adf01340fd807e9ab3140427b46b59ab20ca2344c6c90d69190632086889adb083c0ec4d6b82fa35a60af8d679a7a19e269fc0491a7d1916322868c9a5f14dc1bf8d2f03b135960c08d638c8a1a0a6b0c683065a357e32286b69abb1c2c32a4d5b802205c26acc6b50d921a026abc013001935560098d069a6734cc27446bd8e021af233bc6450ced354e1358cec9aa30c0c00b83a30641353e0b086859a7a1a126a6c53119c9352e1ab851e9a9308440ea4d4789d219ee33d870b0da935160cf815e9a87085c0c04d4186920ca269fc017001934f6384866e9a77190c1be4d3999e21af269bc0bd003a34d602480ae9a671b6c681cd2d06fd1b5e36b8d029a630df468b830a9a5f1a2c696c6c90d7d190e35f84e90c861b6a695c2111a22339a694cced19cd349e0248d25804a0032691c3b51a430dfc68fc32d1a3b1abc35d4d1b86fa34661878d178d72345638486a29a27065c0be463f8c7e19ec13581809a231a1c31f867b02f9343e136817e9a1b09a412a4d0b82520192684c0491a0f00740064d0580920032681c55d09d13406274832d19ff1b54357c70b0d5d1a2634481d699e713a467981d899fb1c043444cfb8c8233e636b84e899ef08446764ce599ca33d62748cf38d1233c638086d699df3394676c18119d71a1c674c70b0cf5339e108853103b1339610881d899c708440c04ce18a1e16ba66fc183038d) (ReplayFast.packedGroup 6 0x33c1248042892b137426c846508be12527c6c4b3058604d27c5c4a709313e2600c831c9f0f0b341024f8589da13c41af833f08ba147a7c1c2410ab53e0601381949eff08ac1168027047a064a7bec46108b20ce27bdc3430a4534a612b8255053209ac6944f79816a02b47bbc23f01a93dd6219832c9ee72b3c06b8a329ee310cc7564f6f876a0dea320c6410d6124ae07080db12553c6e2068f1a9eaf083c7ab4f6d885e3dae20684069ed3095c6c68f291eb63c8c26b862a9ecf124420548a19142035c45d4f6587660cb27b1cb4501ba2b3a6d8c3051b613d861828dae9ebf051405a4f5d858e08ec17e4f5b8c0617f42558f229eb311bc31c45718b7215c27abccf90daa33f46748d1383aa07b468981709eab0b8412c4f5384c63a0a7a8c46502013d3e123855a9e9b33e427486bd0d121cda7a5c6ed0cfd3d0e2858f429e930edc1bd4f4788660caa7a2c3e506793d0e0d781909e830a340e6412784ce0952032c12700c93cfe1f68dfa9a0b00546824f3d89fa07041b08522972f084410a8f3b12f6008c5cb4f3b804e00944ba4ec19d821b0279cc4eb06793cde32286f08e0b34b43824f358a120cf2799c37f08de102c798c42f1d593ac61b58eb09e5f037455e4f2d81ba2aea510ca2101ae2aea044c0d70fdd0216044800301093cae2048407087a3bd2794c6010bfa0b9431a496592ca3c9e06e894c9e4b180c2fd82c50c292d7e5af80dd15dd3c8e16586149e43035c5304f1f8516173a78ec37f1e3711bc2044f198842102239bc3b70e6d3c5e32086729e2b2de4789c0dd162d1cde39b83289e1b13a43548f0c9e2333e427486bd0d520df4787c46f1e1b1024206830e9e170d6c1af8ef508161024221842109c911e625e84789e1328a406b8ac29e0f13ec1ab831c9e0b12442044f0381ae2872780c4ff08460c826f9c3431be53bfe4aa80d7127524be4a480d7125d3bf621784069df710bc7744ef9852a173a77bc4cb08153bd623e848509c93bce22d84069de3180430a82f10c553bbe25884089ddb107c2044eeb8846101a774c46f08153a3e67c84e90d7a1aa47474ee787f20c3a772c0bf00fd3b8e68a830a9dc31a247564edf89d20edc70d4edd876a34e276dc3eb0ab53b661f2855a9daf1a241954ed581be251a769c0df129d3b4606f8aee9d9f06cc0c84ecd89f213da765c0db0fb53b2667e8e7e9d8f19643454ec58b9e1482761c0271d413b0632281d49d7f004c1ac8d969d7b0d4c19e4ebb8a120d5c19e4eb987ce0f3275bccf919fa352275ac19d02b93ace6ec8eac9d63004c6c04eaf87c20c72750c5091d413ab61da832c8e1333e467e81d705321c22755c0df15753aa6012894c9d4f083c752c26d030119ae150813f0cd61a5a751c20f03013a861ab833e9d3f37641954e9d89f6005c6c0831d08b212bc2724e9b8a46147c14a8e9988ba173a74bc2ff09f613da68bcd1706f53a5667c820f19fa0752749c19d0cf53a4614c826b04b13a3e18783f906f93a3610781d48c770b2c31d4e8b869a0caa744c1ad02d93a1e2dc85729a3f0edc68f837a9d0b0d0c1954e83854e095a6c3c5031b0d3a061f680d29cff0a640eb4e7d8352064273dc3a9064139e617181489cef096c2c34e7586960caa6f9cdf3067939ce0d2815c9ce3075c0b08e6f85321bea736c2cf0c2939ae0ea8e698d0a0572733c64502ba07540cb820b032138fe02580171c1b0bfc0064d2585fe3492704c5b90b371b5437f859a9c0f099c6d34e038a0600641904df387660dea6d3c2b704ad361e00c81748e6f0dec1a1839506391c2e1ac8021007d1c2612b825b1b751c1e142827c8df7096c12b46e184b6058228cc3b7065911e60a58478846f08dc28c405f87ba017a367c2ff1be51b266d387368d3b016471f469980261a72310c28d1b0d054631686208177054405d45538c66154a07dc14f01f503e60a780f88c1718bc305466b8d9e19aa328c6990ca1194e36486528c9f1b2432746c58e0e1b1236fc70b0dc11936385864c8db71c2437d46cd8e121b7a274c6db09d1135636684d48d971b2c26a4dfd8c3214b42a74d3f85fe34fa09fc14b027d33c62968cf09b37130c6cd46358c6a382231bc6371c0d37ee0ac8e0c9bf30564701431f80320c7a6eec3031bf9076e16081da9b4700446fc47178c661c5a6cec2ff1b39363e2308da29adf00546b74d8185fe363a31dc6371b0103560ac80d4819f056406740d382b2034a099c15502650c7617f831c81a30564068413182aa04c209ac15502690e3e181838e8293054c0a4414582a605122adc63b0ab5156631d85588aaf18ec2ab431b85fe0c6a190c2ff0641101e1828406880b0c1420246398a6e0df218cc2ff06310cfe180833e86770c0419d433d86020cf2204c30508110e2e181838a87270c0c1c940ff82ae03fa080c15702010e36181838c87230c0c1c846158c6e18522e9c6390ba518ae31a862a8ba318e42e845cf8c72173a2e6c6390b99051e0a981468c5318d431446278c6a189a312c6350c49184e31b86128c2318dc308460f8c6e183a6bac2ff1bb91b460ab8dfa8d3f016c6ba42ef85de1354368869e8d430bbc350869e9ccb00941a04d218a6614d461b4cf18a623152374c533086611cc69043d789d233c437443d1842e08545ef423187ae136c1e8422b84560bd41184e63881a)) (q (ReplayFast.packedGroup 6 0x375e26c84db0682375c19d51078a723c92828c2d902ea41446f05105876a3ab468e8cfaa0670f8480c840b20661022881c41b1b010c7e17f831ea2030abc13b82589a13003c68450ff8a0e3a5a87ec50906ae13ec29150fb841637f287cc52d0cf543de1338de0a1eb156c29350f38686065c292415382b2054c878c025078e02b27e3c19d1f8e3ad2877cd6702b943b62de8582a1d70e0404250e989f216f429250e79a2a34f418680e702bd439615385fca1470f9c85150e3851a0a140c950c5882e02ce1a885b9061a431428e40b18162001c05950e1854a0bf286fc11d21bb12b470050db86c2008419e50d9807a010c1f88dfaa1af24b409d8a04a1ab0954103c2bf04b1080e10182f9040d434e17d82f7050a08140b64f6f808600f422d83f109c935061de8d4088a714bc7b7444f88a6136422744d3850e08f40c181cc828f134c0a44143828e050c12c414785c641340a384c7081543461d18784a19f13c4866c1950326095412c82db047a0a3413282fca197118422c833ea193135c26f83d283ff07f40ff82fca18f0b9426585a90c55431635486e2a18701541e3838ea183144401390350682116c1bb50bf8a1e13da85ec39107ce42ee26183d4a1730fac7c150b787ca155a85ac1ad0022007c27e850b1e8605cc2bc90b383260b841428794a163140c0b9507b803e00447ea828f051241ec0b94fd5807a37e47ea50af8c22185426b84ab0c56180a856c2eb09a6051a855c4ab0c2542a600081650321429e0f38003000e06442758170a14b184c2c4509583f6079c0f4901d21290a5e25a8296a14708fc05180d0a14314f417482df1fc1427e29e82e105b23f82834c2e920d10a5e14b8613058a07a284ec53d20fe1a7c19e834120b7130482d5095802a07ec67f908d212a05d284dc05703d1426610581e6a12b0afc84a4d178736345c18750978a7a3f8c0f382db212b08f417e5093896e3802848c4b31c0106fe00881bf02e5423e1a8830aa11b07ec00a8cff051a05d2845c40b081211642285035804e40d2844c011035a4212843c4af09c942160b882c702e5420e0d7850b02e200040c95081804e0d0283fc05b071d41f62bc81ad20f713ac0c9507987c20f4a83bc2c902e93a260088e88a0eb16bc2da907388ba174a838c4cf0c5141be161807ea0db1944355506b86960c2a834c4cf0c55419e00f81b503193e062888f80a0cb03dc0195037a06e1472831c4c30992102a830c48d0815417e0f582c103cd41760dc8f94a0b7116c702505987760dfa375c6ed0dd5046616181190265415e1d0835509c9415602d853d0a22009c7f0819120a7079c16c9051850e4122827c1eb2092079a826c2e3099a052232ac3bb06fe195404c504b85ba05227f1c53d1fc5412612182c105f9411e23b85eaa08b105c1865043835e142c29250418322063427882d903d540f6011903c82af05640ab801f002206b401e503f82b2054c81ec221015540ee1ca830ea0730d0c02250378d121b8a81ac511067940ce22c903189921392817c48d072140b616e84c70236051271ac2451c6940ae16681329fdf0354067823f1fdd40a62d28f1ea04f11742e84fd388b23f4a7d0c0b3015e13341718fa088d714f40f581e7058209141044297859e184a081c46b052e040a812c24d01a91b960d1851d0dca05fa811c26504a5408627e816ea03f1234204501d809a079c16d81e8a03712cc2045019895212bc2045017810e020412280d29ebb06dc13981928f2b1e547ae4f0b8f2a3c2a74ec7951d393cae3ca8f2a9deb1e5477a4e058f2a3812324c7950c9136563ca8d949b431e546d046218f2a18826d4c7951b5113963ca84e485fb1e5417e50159c6e0ca2809c39507660e3a808c53d09ed0f5e1eb854ea01f3c5c0b0463d84b618f26e0cdc1061940361d98328a01706b40c95009874635d2803c3c707251e8e2398d3a8f2b1e5406b87a2a00b068c0be5003801e36c2800c29f03b13ffe29f8e969ffb10e41368df49ff7158c2744ff980ae04927fbc49908113fd609980849fe734f40af4ff1873634e27f7c05303cd3fb66fe856307ad165e0138192841b158c10685969fd70d0c29346e183da1b827f4cd471a851a8e351832c9fcf00747b04fe580b2123c1c84ec783b23b1c04c4fe380b607a27f0c05b03d53f7e02783a3071d3f76013833e99ff07ec67f4e098aba38227edc6871fb31b9c2a64fd5803e3f527ebc01d1a7d3f5600881ad008515e600885789fa7100c22645978c32165a7e8c6db0da53f3e0cf817c9f9b09740af4fcb83e236b27e4c55d09d13b0629b8ec09f8f359c0be46e59ac61b927e2c26b1f87096c12a4ec19d820dea6edc0211bb5150e1a485429f8314b436a4fbf827602627dec55f1f7714b42744fb9807602b27dbc53103a937166e2830a9f6b1a241944fb383da0572346c68d03b1390e2ae8e429f63085c0be4faf80420cfa7d6c0211c993eae108817c9cd339a40eb416982d2095a6decdbd06193ea6217820d0b39340e681868a84271664106c6ed0db101ee109820d05dd01ae03d806a9f4f370c0ae4fa58daa1b7c28e4fa3815e02cc7d0c05102893e7e1948f9d8ca21ada7cdc0231a7d3e660d68f949f2f17646994f95803e064272cc1f11cb139461a48e509f27372c1944e519ca20ca27c8c28b0ba13e3e003800301a2) (ReplayFast.packedGroup 6 0x4974590525f995613f45e1525d89f22ca2806ca9309f22a2a69bd00d1a6d496e53d84f914ed46b620b91aca4b313440a24cc1a4b231e427d8cc0a4b313e427f8c74a4af067c877d0ef1f9d48ae208922a8cbb19743695255859a07a2929c03d1bf2010a32fcd7d065103ee32f80faa4a307340b6465d9a2a1972927c4930725493627585bf0b593e4e1a58f92a49710742024e33842a0ef47195249895a021a923c531183d49160ae90991f9d490e0ca8287032149069208a6109f62a32920c4f909fe2972805c2792015414e27684eb0442394c0e590531be13e4e7c9906a90430d24410523f8322065414381ce8adf06942b7523d86960ca2918c34b20893e7e1a68f9f24610a4e1498040a47703f401e52398696373291bc23f05f948d60d280f706a2456c8368032a46709e42d95231869a0694832522f886a0cb2173c2e7028942be8578f28a45b10441a4922b861a372c234c435065503f607e810108d20102914c4590851489e26b84dd0895489603f8083096e04ca911c4c31f15488649b80d712a1487e2179080a43b0d0c1d99034a36f009c17581b91f2a064c81491b6a4370d0c2178fdc8f93067c0ce87c8a433013c8b684e5077e0e3a90bc4ef1bb5485606583d2a42713b4155825905c207aa908c2a3058e07a2907c393071e13042548496a41b0f148b64e8180fe3a04043520b8522174a759c52f1d6548261ea838ea40f46b4369415986a205626e0c93501ae253a0acc1a51b8105560aa815900fd46ce1a491b2a40b257406b8942a4071024205920188b210b28ffc64f0ce947f61c784c3092d47ee13c818ea3f3137c1ea51f7858e0afc7f151f5856a07a28f9c2fb045d47c62998e9ea3df25cc8f6c0dd12b947ae4ab91e981ae24f28f3c2e10f29479649c80d712a5478e29886dca3c324fc8efc0d712b147761d99080a3b718ac2fd51d989c211428ebc2e90b5d475616c82fca2db0e7c8b651d3878a110c6eb51d185b247428e6c4eb2399474616d8f80a39f0b0c09951cd887a432c2034d3b88ee34ea818c393223640c28e2c2fd04e647128e5c4d709b210b28e4c4df09c210b28e3c01f032547160da8192a007007c80151c381020b3404151c1876a27128dfc2e7029146de19791b7065e3b6429351bd880e102c253842ca37710f41af8fdca3730ba431451b78482149a8dac4ab0c1d125624a8100a3670d2c3e451b1881613241ea51af8a5e13a28d6cd3d1a2a1b6c0af830d0a3615ca8d5c2950ba546a613c82549293258406e8948a34f08447e74711885e1c428d2c95f234703744a351a18726446c26783d4a33f0a7c673519d86960c328cdc52f138946668cb895301b624a28cbc0df139d465625384af0721464e4ad919181ba25c28c7c53706fd4636136817f1e96390a819d0330721462e1a4832aa3130d2c6e75187856a095a84cc1ed2131461606f895aa3071304228502f891a40bc819d033072546062318406a2ff129c272517d8dba09ac6b1817ea2f7037c4ab517980420d8419f51778566095a8bac96322e703744a5456f82be15bc28e4e7f9cfe095a8b8c4351d3d45be4f18533138945b61d284e4a2d7253c06e8966a2d3416c1c9516792ae459606e896ca2c725a48b0c0dd12a5457e4d0853513c5454e1388254a273037c4ae4d29842234a27eac1ad1fa90836296820ca1c30b64870468d8a6a1a3211bc631046d41ee0d6907aa0a31404828509780b6425a82bc35320ad11ae02d846a8ae315742b84e878aba3a1a02fc45700bd44861f09152a1a70a1c8695041843e41027f7d1211fdd415682a8f80a253141c89c46c58a0e1b120e5c023225107260e582fb0391440e1b39102a1e301548785109809e4422144c28902013f4e2608fd2a2bb08ec2ad4f5d8a0e3d72817c539205d41f600f907ca10713f4841503f80a640fa81ec0532079410e27e90429ff30acc7fc51598a6e0dea79ec5091e791a76182869c8d33008434c51498a7a4562892c2df2291448e1719124a1b7118c891415380aa054a840c51121010bae28490da828f0bac0a34fdd8a223f7285ac157216940a622e9028a04b0fcc8124fe18a7a3f827c4c5031f1118de25c8636a0230c0c808515b86a20c32149c2930201456602d8390a2af12c43094dbf860236fa8aad0e304a9454e26f84e107c60c7418d84ff085545461de82171c2144f6151910c893b158c89e449b893a135c24d514f88720caa8a6c9b7076a270a8a5c4f109d60e7418e83e3071d45262fb86c3898a18a2331c6c30cc515d636986db0ae9451e0278390a28b07c46dd5143861e1aa48894eb78a623ada7f6c52d1fd945060cf867aa27f111c2054f379e6e153a89ec6190b3944ee2118408a27313e42de851e8d8b13e42de852089ab09642d4840a88771354362843aa26f03640708a26a26b08ec1045133895a04ca86bd0d713d940ae256902aa2630a9412b512f8546095a896c1f102b944ae52680d916a93a7e1a48e9ea25308840c85127842a14c42a65125899a051283fc53d20fd448e14885770ba5448612280d4a23f109421384e4a23b0cfc1f18340a01f139c807511b87220f841c9511984c6095a88bc01306351b7e36f86709f5f0d647d7511585663f8a889c53109d144460088d06a21f123c205510d8446086c17e4e7b802e39ea885c257050a0962884c3a30719))) (q (q (ReplayFast.packedGroup 6 0x3bba9b0c45123794d7e02a80b4a0e7409c8d490db04ce41cc20350278ba2409c8c0535d877a153a9adc193047a06529acc1b1043a3e529abc61121563c643094ef78c5618d477b5355851e09529a9c45f08ca101a670cce1265e482e22e920aa6a3092406a4dd589fa37529a7c459096213929a6c2e105b609629a5c28f0201374e1818dd2a6930b1c12b4de19bc2185291bc2e1246d4d1e16c827ca68b140c0b8532380a60acc68082570f2a07a2947c3f32645484602681fb03c5414613390509f0f090c7c351e7848a05c28eac511251d1cc61648e008e5f0484396c2c9212117662dc83510dc905360a7814d0e5a1cbc2ec8730a19b0fec36a4ffd83460d347fe44f3850a4752004c4f30012433273ec21d1cf91bde14291f523ce1bda897c4ed009a48448974d5f9c82068c6af9274a6872c549a0c0d714fd4cfe28484f6a67b105c83650c5834643126b5c19d1ad5033606681c306da011299dc275028907ae29e805b0556087c0f550b1803242c299cc40b088a09f298dd19526354cde1f28f82870312a41c08498a66b016c29e81e6a667097c8a9533189521262994c2670a0205ba24dd3290935414e10c9052a65f09e428785b48e0f09643838256a65b1aec995c6e71bf9495602b925502394ca624b84a920fd4c9e12280710411496608e82e385c60962829c1a920a512e60559259015d04d625c8134a14f12cc099505383ea429c27884ed20a54c96159805703c54c8e12680d0a14f07d410c90a6a1cf0004133825520a3414412b464b8c9606748738032a643101c00084ff26194c7e170824105f945760d784fd02e605bc000915d1e854c7604083e7013e405a819c4f120654c6e22c9030a63303645a15317894e116426084e4a62b2b34989c0dd16854c369868d96a6230e6c1be530f850a0a2c2c1530d8642416c204530b898a102a843cd97063a11648434f4586b63d1428f5309898e048a983c3a306394c1610b8bdca60733a47205099833a3ad484c817ca6033d3c29152ff842235948f152fd814e049297dc07921252cde02c805b166d4ab628392aca38b143c8e24fd5803e3f52957c4f9255d055e00f8156a5430f8c950520d809e48320aac04d02a94b2629792c8a5070c0c941528f803e4a3a0a9c05502a54ac628492b0a017143c805502f8a7240ba83dc2fb20f5001627e8004a1db13e487652df89f24b7a6c5c3051b15400629a9000a3eb14ec8fa470b80261c2a935c05924d5493e02c924ea2f314248bc52f9801e02f400e8040a5ef0c0c01286f2a5eb02642378299027204926f3c3031bcd349e1808d26a5e714dc64952f1807248fa977c243059e0812976ce2922b54bae1d8838ca5d3288c00887dca5cf067c7d350a987de3d3a829c16f215205c281fc023207e414a859c4fd216546de28591b6a38f142c0dc91c6a12b013484a4bc5978a14dc5d552cf838200440b952af8a0e0bac1b092aca49b014c0f4505380a6414a002c005001242ca8a2c055078e009495746c786061b1a732c3c71cc9422602a924c9ef74b3c7bd50418a6245120aac53b02a93dee3578ce906523dec0be4157a112055c0d6857903ea4102935c53924d5493e29c924ea5cb16dc2924bc3975214f45e152e387d61c52316c62d0c5e179a820d04105f94b8629287158496156a305c7150c1542ce28590b2a5bf16f42c052458cea1a0492252dd9ac6491296dc52d1791179630c85e488eb11d41bf52d99e96127296bc4cb0c494b561f883769ef7065c7bd52d3882e3a1a955c53125554b4612481c6a54f14b495352cf8aa21532966cd631a854b2e2988c3aa59314c461b52c78a5a2fb2962c52d181d4b0e298852d188d4b062968c3c9a434af46908c54a57f14bc2968cb6a57b14d429b8cb696ef14bc2968b76a5770e6c46252b98a5a14bc58a527ba4f6159c2b28c5a97232e442b2927ca56f49fc2b28b32a56b132c3144fb39f66078a959c5bd22d2160c2588428a5630d7c2e3851ea55f0cf40a98340a4d349a42d652ad8b7a44a4292824b1db14aae36a8ce9255308447524e778b6e39da953c6d9254b1bb424e52a38a720e4a950c4df09b60fa424b838ca51f055c947529f872a0e328b4c5bd0b0d054e0a983c722d2430a94ec26d1a8541b61a881a322b641b48324d138422344a94dc1fb02e94a662de85aca52f14ec0f5529588ee0df2949c35b0ab54a466548563194d4a3e8448f99035a15e40c9817304760b8487182fca1673d0c0d78173216605c2946d0e30f294a2e16f862a82ab42540fd8154a51316242c08291204d120629c8480a50f4654202528586860cea941c53909ed4a060f681e2a4ff2c742b18b1ea4fb2dfc2b18b80a4f731142b18c469fb7139c1088fdb19cd49e62968ccaa4ef105c8ad4e638686398a903c41704ba481a93ac35120c949ce2728ef508421012938c0bd244949be1e583c309c937ce33a84158d5234b46f9830a869f0d3c20a830ca4db14bc1dd8d32a4d7124c1c851c584324712922c19f2489471610f91c48af715ec2fe5219842e3f3a240d20d0912120490c50ef833e084487751b7a36e45e2906c393241a0e42113c2e1044d49360a9924ca4d316cc1729070a49b430c1e3903522d24202220c4412499499e1a680f7034600ca932c28b0ba5498e16e81449cab0edc72a8518a4c32f0c2808cb2a4bb) (ReplayFast.packedGroup 6 0x142427d8447067e0ce4000938d1d5e102a6c4c5bd22d212c42c1400589fa00146c4533f86024cfaa21c04f205d510616c817502e60a1c82452998a0e4a629ffc34d20c90c4629c911f062212241c84f958a163e5400f82ff06d6004c6ba804107da38ec04d806927fd50fe10e818ca87b4d9c232828926a950ee15a909f84ae427c12c54398812101c23d843f09c950de24783a3073a0e8402c841b09ca0b0c849c4cd221d0b0e092811f0586424a80ac783077a40527d2c55d0b723e929c3c1f1270d3ede1088fb6a86b0eec297839b06f5427e1428fe11fc6427c3ca543384a23ca269dc5331a7550c62888596a35f0d348d7542f876a3942835cd111ad93e767ce80329b9739d46e5906aa85b065c6e1542b80b640baa14c043007a0fc41b84dc39b86057aa13c39b0a5e3c42825c11f2096048aa12d41f09d1508e1db86428dbf0d440d2815f0dbe1472a10c3bb1fd9507e34486a9065650762178f6b0619506e2998c58a35f0ed47da91aea0271a24354832920260c2aa0cc21519e5366e2478d9b0815505e0608080a82b1abc75645739fa215ca8bfd17f0815504e589844715fd4c6e2748ed7869a3b5a6cdc4ed091e016498d457b89da09442bd43cf898600046cd831b07c60f3ca08c40708f61922a07c40b26374c6c204540d84ae442c3ca540b80ae36d437b9176a813092c14382fc8c8f191c05d540787e200dc06951c5803e4712a02c2b905b20952a01c2af0c060b9412c5401800e0004043422d85e20be41164f39804237a41ac8f38a7ff08fc06853fd89860f4a6a5c38b071a13b40018320852b13ec9c68d4b21fa000414a8e991d414fee22d84e4a0a3414409342b185820bf415882049b030d9c6c053f989da16029fbc4af07d213929facbbd185a4fce0f888fc9b330f846cc53f1888a102a9f7c217042226929f6c2bf05b60bf23d1c5670f454d162b384731a6542c600c80270a2206442cb90b1268a0b849464e9b883613926edc4ed09e23a6a27ac4f51bb54fae0008007071e36541c853e9876a084469753e78aca37647a353e5830233ac9c3532188464c829f1c2f905e208bc0f14d77877a085c6bb53e187c613929efc4030b11287650e81a314514f760cf87d690432074410881aa7b706743e953d985f60bcc1144ef388c23bca9ebc9ed01be289a59ec0e116794f560f888e2849b09342ad53d3986e0e6c60f4dd78986375a9e8c5112102447426184e49af33a9409d8d789d5f130c253841b24de13946ca8eaea79f07c40b053cd898e133420553cb8a7618a292ac2b304b10aa61549254a79314b47f4532d83ee08640f1468d8a5a0eec996837e836b158c30c829f04221a320d8c1b1036a0bf218ac315269e0cfa9e3c3e1278b0d8c18e53c389920c741f09086a447101c911840aa783108c986406780420c040078dd50382019c93e4e9d89f60c741d38e9ca4fb0d84010804097232e442b3927ca77f2d440708c28a77b14e48a2530da61a101a9ddcd6102f94ee612c825523a20afc17e532381be2ae23c9c793264541463c99050a1cf1e4c87340098f260022986c79326194a363c9928ca46f1e4c91b50878f26421a9a7c793269d4c7e3c9931ea6371e4c98d50318f2640c2990c793264140ce3c990328def1e4c37b53178f264c5a279c79309e500163c98004a1671e4c85950958f2642528e2c793238949ce3c99272a4df1e4c93744818f261202906c793241940be3c9902ea2db1e4c8b6511f8f26447a89ec793227907fe3c981fea1c31e4c8704f6f8f263dba886c7932219416e3c9905aa19f1e4c867504f8f26413a84bc793212d41263c99048a0af1e4c82b509d8f26427282ac79320a91e563c987949e171e4c7854e9d8f263a72795c7931e553bd63c98ef49c0b1e4c70246498f2619226cac7931b2918863c9862089cb1e4c27242fd8f260bf29dbc0dd157147367ad8256a2ff1e4c27583410986447420391cd22fd4ece1ce93b3276b000c1c753b386a60e741c7831d000e3ce27bcc793004a015419d93170725345e02881411ef1139e2738d16a7630bfc27f90be9ae314246b84e2f8a1a16b23d0c5031c5d1e4e3d08792a75f004c37953ad800e00fa917cdd9245d4eae1da8cfa9bab00446ea4f1783e23c5c896464183da19029d4c39b0c71353e6a78e8c8f43035c3d051f5809a47d29d3c299201d018608380609f973f2c0f88f16a74b0ad412c53a3842e3fb29d0cd3d1f994e7e1ca8f88a73b06740af46838d0606029cdc3bb0a5e11d29ccc6b30dda390a9c1d3831ad94e5e0f8900ea72b1aec3608ce9272719149c8cea31d2235b218bc31708114e3e2858e969aef025c6bb817ca71b0d5c6c0538b868637d29c4c2151fd938561dd82151c29063e0d7850b031d4e1e29b81d4a70b3a349c1cceb1d454e066748ea68f0714c43c14d039a0607529bfc20f24ad4df61de832ca6f705dc01453798a1a13da379c3030de54b3e27e92ce8de70074379537785be0ae2215c4af08554dd612f8254a6e7137c1ba537189f61492226c4c908994dbe28785b2a39f12cc8e7536d84ce14042c351e78a0600640dd91e700894dae1a48dce85c70e6c68d42dd85ba0b8a9b4c4fd037a479a9b3d3530201081e13c8207235147ee28791faa6cb102c2048459099211429b1c50f04f24d6a777c4c108111846308861508fa)) (q (ReplayFast.packedGroup 6 0x1c764f786c9a7b627b21edc3db0aa50eb616d879482c7090c0b141298f6604a44064281a7ba0a0450e409189ba13841d6408f89860f32046c6c9011e1d6c0468774811f023c04887548d931ca4395872681271b24390871d01261c7aa6bc0d915492aae06c8aaa947303745bf484f9472292c53493e914e920b640d884f033e20b2a6ac3bd271138861de8e20a9a714342238338a9a3520424384e4a99f46a413c850f2919533612a840b080e16c42da850721b5532e260845109ba126237bd3a50dee461aa06c05705663404a0681e884f709ec13982fca993098413282fca98f003c69354c589223c146d382b71b6a15f42ff82e509aa3bdaa61c0dd158935e610b8d789d2f14e4246838a8bcb158c2f245ed8bda3a5aa60c52d152d4a1e286805b0a7a111c8309269297e11ec94354bf878a0efc272846328714cae296876f042a4cac34354bd9aea3ac41b58dd5259e070403a94bb808a52e61478f50a96f19143c154b5954203644f754b385fa07fc0dd816ca2a709848a94fb5869a3ed47fd54b18566427a6c0c4631b0152be35586770d4a33a4746c17f1f8a057a688c20f1a223a32a56c0270a220642958c48f00b20e341e283bf0812102c825845909661392675cfab19d63eda14ac50906ae13ec28f92b10b82118c14a4b5596aa37f2a55c43904da4542a54c3bd1f62085c33e87010a994e7e1a1939ea94f17742a754a58bc2153a866c3291b9a1abc86653c1a51e4eb2173c0ad05ce02ba331c003083313fc9e04281833a069451d40f981ce0a0420c866301f14eb600193ac9037206c5da81a31729528e8a786891ff54f763f193dd0fa91cae2a3872aa94306740cf883ea15725e40ce87c08be317c4855415185ae054297dc2c925f5527e1f9824ca5bf116c1f4844525be12d4272549d89b61384225549b8c920c72a0ad4150d753a7600b8e9ca9330f0c01283530675525e1ce84e4a08b0d2482243118a723f7c9838d5107c60c42a4ac19f1b85524e23190db1f2209522d8c259224a16c2a48c0010006130c26380b4849716f427684f12252149412581c4a91f0954a46d0e304b14bae02c848309b6135c975548b8906136c26b840b09924baa9d9c3bf276552260938f9126d951e62d985af05be4ad2871d35b032a438c9f651d1857e009c28891d126b651e2a43c2fb1d3213c42768ddb04961492a42c055205d520e2af8842a903102c204947f888651f620f84e4a8f715747e8cfd11d0d5106a208254a05702048158082a8f3438c17e53df8be24f7aa3bc2791b6951d6211801709fe4c32a39cef70bf551c68268124a8b313b42c3545589d6161aa0ec3e307e202b29cdcd9722520fac88f536f81ba201a9b1c349283a462a268c3c1071d113619f844d067902a626880a9237d4d161f59086862f13fc2118319062e365a919c48f281d46866a883a3009e4206276838ea0d3121c9f84f478a664d12772d085040938c612b8255053209ac9c1496d90be14dc420463589821262315c27926dd189e1a48f468bdf01247724475a66607fa167c2fd03fe062e0de8170830b09f40d482fc82df05bc646856718f105be2af856118f905a60709468800b18d414c82e90416185c9ba8169224a001427584f10a1e142c2888185031605bc0b8862720d23bdc9948db527da000c15a821d072611d4167400582d20ba49ba80050c524ad431384d904f248cc84181270ba5001631a912502d20ba4a2c85f50bde08f410e80050c564d8c0c9906928660e4c001816c8c57001c01391a0800b05a4174863528b208f42fa8005043a0ad415b91250532185c4b6862b004e38c48b5462b92da18d41749459056e4d8c31590691dee132c84082ce9c634b243d0820b004e007c718840d08124efc0ec86870dce4e6a718d2c91c621a9c9cd86f10c8a1dbc41c8c2b22b6305a9cdd2c90a9e0eec923ca6701ae2bfa718ccfd0ede30b24b6c635056a0ba4a2c81690bea4b2411e87a12652001410e82b7224a0a64105861708ea102c204842f081a25b41de854f16ab38c4196496d935e4dac77f4475a48e11d44b692c9077a153c37786f10d1219146a0876f16a911d69648475077a153c37786f10d1219146a081d901c230fa23ad19b08ea266c4e389c103b2158467a4475876a153c37786f11a5a191423a81d91339491e3d08b65135e1e849238c1f0f42076434386e7273631a41db854ea73707643458d2d0f4233cc2b0939b18dd18d6174937502d2095c131826705fa08f410e825904f218d43138ef728aa051c0b88003024a519aa37ca0b28db035c552546b81ba2bc2a34c0dd15c5519ea2e946596f6518e06f80db13d50b3e16780dd01c22c02a30d11905f9517e06c8a44a8bb0384a2dc0d901ba27e2167caa701ae28320b4c2e926ea08ec17e82cf03fe076c3ca816904a609e40c186350c4e42142768600a8b30a9c15a82fd04524dd61379374a8af097c3ca545589da42baa29c52f1c2641627cac1b91f29416629790588cab14bc32a420184760802803c055200d514600380031b2e0c6c27583850679513e000944d8a1a111ca25c40b080e0d061a0911d0986129c86584e49f77158c7dd5449888e46f2240c04f090113ce15f84f2a88f119c2e752938a1214949498520a88b1324843538d89f6004c8bc8eb11bd20bac22c84af09924f1c2724eaf86ae) (q (ReplayFast.packedGroup 6 0xec4260838aa91b298c06c8b68954b037c0708aa4a4372bcc06e8b609f4b53d45714a1d833a206a4c0c7f501ba2022443c981110e28744bb4df786be1392676c21119da3eda0d5c2e105b20bd41788df6835306a40d582fc9ccf07c433b8e669eb32a2406b8b1e9cff035c544478ba0520a2ca23833e8d4f3e9490d8e0888af099c9b6812704ae45a42e4934687bb0c3c6e386a704b633f473f414f82c2371c33a840d1a5a3d6420440fb800e5232016c457029e0f7401680fa8c630e9c00b8daa8c5f18cc31786310f1510ae6cb842b0639337e11e8cde8af713b42bd8258ab2f13b4157825904ae0b942bdc57b1eb55046219851887af14bc1eb4c798aba159463c53ed89da418c1e6924d28221022926d19508c213923cac21b04461e549f6924ca4c74f349314fef80763fbaacac0e128c5564e17d826883cb08240f2558f85fa4434ac75591833e158c746558f803a014c06184b88387547c0e149238abe158c491556384320a8c17e5237803e549413784eb09de3e640d680112ac6563c131923701f9563e74481db04ad56369a98288a197009c865539984da10e49cc918aab17037c45d4e4981be1eaa2b7c0f31c9102ce3668d3d06a206942b780b2ab1314cc746c6d30dba34f46b18e8cab0f431c30155858ac614cc36e558384ae0964ac0c707050a55fe1788268aafb120c23d8e9b080d55ee0cf820f0cf555e6298867aaaef09b49534e5da56639747455575918e035c4565573919255c606b88aea06f06941a690371d1555be00f94ceaadb03b4019556b880644949974fc199d23f02ab4c05b281d559e27692fb0bf555962af85350da513be2778e3b802238eaab1cf99035a010aab0c00722fd557e1358fa6aabb4d4c8de51f18abe47c2aadc8c501ae22aaaacc40d1b9d555e20484f904ae17c4a93552b833e54aca5795558d6e4d8aaa9c8d32aa303744624df9833e09b46e1423fa992546204dc0df1189010e0038003008600f404d823f1bf1553e205954d8a0e1b0aaa5c259218e17faaa4c2f1054e3bdc2ff52fb8c220b2c741526b80060adc6d3926b09264bec091554788724a9aaa2c0251ec1550e20482570e5a048a71cc3bd1c721dbaaa0c5632a7f14d46a3553d81b622a2a9dc42f1d0954e602c902eaa6f3bac89d842f08de3952a9ac21127c91cbe12c8257209a1cbaa99c48d227d45fe223917e99df095c135829919dd104e2098347061954c629b8e7183e239c292ece6f03ad44b633a8681213137ce1cd8df32259403680680d724b954be0078de280c307c405c8eb5041e19c433a8d5d0ca6018404a552d832e082ca56552b9ac619dc746552989da015c909940ca1c7008c8715527880e09542c2828b0b4a409aa92c4eb291d3cfe03a8f3eaa47014405a552180760fc406a551f850e0a3412a54e9850e53a2a8ec56323c5541e27684f1036e170c2d994df0a4a112e22d844aa077103481d54f185ea541a6a3cd471d45378e1818de282c7058c12a53b987760854697535b89d653c2109c5b90aba084a8aac02726b645549dc551b877a3912a8cce8304aa545e13782fcaa2b0ed47225513a32a1184a88c3c909c9070e0e182fcaa1f107421f8404aa1b0a7c995550b8a7234921aac355087a0cfaa84c1a31f55541e12484b8998f331c2af8cca845b08b491f43a987520c6aa82c19d1019540e29a853718e5540606b8aeea5bb19dc96e54ff825a0eaa850d0a10c514b8e29292e30a3d4c160d18fb08f671ecc10a9304a9fb11ec27254fb8b6e149a361c5bd253216cc17286c29f23160c2c484631f2153e62af8d3aa9ef035c52554f581ba2d4aa79c50d29e3009ca77d1a9291b09e4a4654ed833a370aa75c4a90cda1262a74c23d030607129e8c23b047e4892865c4a721964f422cbc1af0b2d5106a208256a9cf16f427c85070d8a14941f78372a88b009c28880131f5e0d64a729445067953968908ebc86130d241848f6d06554ace0d2815e862b13ac18a50cd89f24aca188c04f0621348e2978d2288ab0d2486640f988aa03e20c2c2870309514e1dd94528f4714cc3d14f79878e3de268bc4db1a2d338613c8ce0a63b001c98e52ad89f24ab27eac0111fa9179629685e4a7a3009c9e85259855a4962839d37520e538ce2988e3282c70a340b14151897e05426c4c4f91b1150fe011943e8edf14c43b7532d809a4cb28eac01123a936662548d98a78f13ec9e354e386f24afa73ec0231cf94c1e00b93068703130c1c05119854644620aac01502a945a627c9168a017007c80545f1858a17c29fbc46127ed4176285905c9a2714c468952a78ac64a9aa70c5bd09f216041659168a9bf16cc26585aea96f52dc8f154dd85fa07fc0de87a09f3b0d340d18f9d1d15476ea0191daa7371bcc181800d007e013c7c74715863a141c9cd91290b7a136c38a9370a62f527498b54db8b6a16bc913949d099a536622e84e4a7bb14f47ef53db8a6e300a970c22b047e4a2e80e822e9edf0fb41d783ab00de365a681c073076133ae970851e930326040f88890943b07c44d040cf819e00fa4f7c3e507a5263622d83f109c91ece4c58211132d1dd64c6821113311d6e2978d02819f139422f80d1019e09247b7475585f208a2395c19f0e4d1ca60ce872783e233aa390c9c5135e0e6c44845fd9dea102a174c2e905b617f238fc4cb2515) (ReplayFast.packedGroup 6 0x102c217866aa92f035c50c51b99c2e33ca557caaf01ae28528b4c19d1c31447e2aa851e9ebb096ca7645b3aa4a13da225c34d27cd112628785af0b66537c8dc8195293a112ca4b427b8b7a13ec28780271d8645a47a28f5d089206cc13d911f29c1475e95286b2a2d3009c75d94ad266e43f211fcd8d047d09ee287827b05fa475c7c0460582be096c8b445e784ae09547c882990c0a179a90fd4ad2862082c1358fed254e0ecc90f5371a992095a843c0130a1a0d6401090869f87067436e8e190cee09ac7e192b2a10f0cfca728449210d17b628382ff0b7a37b4125937105e60a1c14694df0b5e43b42f686288beb537c2fa4f3d877a085c9dd40678022070417580671e7a49f404e928e838f0a1c0e35603833a1b543698ce91a7a58060bf8fc5273917ce26285f31f1557fe27e8dea9d374b3c75894b9038235d41b594bd0cda3a6c1f68044a68f1404133812704ae17c47c841db835e099c82890e72652095c00a81db1e8509361268044a10709549a38256a0fb00448284e77a06e39dc72e4eef885e0d0c7798dcf08a2103477743ad835a007c83e83ad0319063e0c783ad210557f607b8f9c9acb08446b250f38d5e33a419590f302fd57ee02986f68beb16bc16f85f527964ddaafcc447088610f427f8423222e3c9427252eda5da3902afbc2172beb456c71490048ad715ac28e55f3abce0cf29efd1cb1f152aa627f842322763bac2c484c127be12ac24c4a0f9552035c507556b9dea520271ec3011c7938b675683b51c594f8623e8f18a1f3085c87c436986d24f82751cea328f9281627b85f31ea91b362178eea8d6b102cab584068b1f035c5024465876a084435a42938d6e358c35686cd034639042c7851c807f0a4c01f446188ca118401f55f185fa06cc13e5229880648a28a6d14d077a0eec64854d989825362af7c47327d157b626285b4a7f713049fd55eb833a34aaaf4c3b51fe1579e21e926e99db07c46765457842230ea6b0cd6102fd499626783d2a49b0f8c92646b5869a1ad48024d1183e234421aec35d09c9103e2078572a36b036453f40ffa6a603fa307c60f236a3bb27aac5ad24ca16d2168cf5528ad04d61688134a93713fc2128d50a7370d4c1df93b30eea526a79cc0131e720d6401095db077e1b449cd55c9ab920f1c02a8403071950e6a1c84830811579600b902a8eab0b6c3aa82b8abc7013c81553ed85be18a28abc2c522ad420627f84231dd6192418c5031809e107c9f690312b9640ac1f883e721020c72818c41b083e102c81891090c92526e276831ca7db123c6cd840b2936442218dc31b06420f8c9f64209858e09a417d8208abc30d8c18c551187825442aefd5df042e08545f055df931e08444cd47758002000c1c784f106790f4602a805b07a21dd2958c059091e4ac41c655dd88f63bb2aedcde909d63ebaaecc41f28fe17f4a68922306715726ae490c299ff140c67f55c796262c342dc8b109d3712bc74d50a5a8aa174417b829121495156a2a95c70b01575e2058407090e3a6aaeac4e508ba4602ae9c0b12ba30b740a255cf804a0ceaae6c26b238d572e20d94fcab9313c473255c78596184aa5fc50d297e49a26c0cea1282a00046c055c5804238360098e0c86e30fa41b855a5887a45b2161c3a300b20b0aa4bc001210d51f622c947ca0b7100c001905a9a9710f422183a1292e57142768d4aa92f10f41df947f2b49352e221843d074257142788d4b06a6525c75e4d4b888610f41d0947f29fa352aae2d3b329fa0e2a199c04f002e003419b83331fbe13b49834bcb922207c45e55227a44e0e8c00b8fdf228e192498b831aab87192498355c1802e378aadfc35b2b7b0154a7e84e52b7740641c65049a092427a8cac4e5232a50e2958c3c72561425e02a802505ce263419e5049aa3e0a8c1559049212d56e60f582fca9b7004c00e8365018a00faa4bc0010639445e27f9289095644ea7bccb1110c203dc53d46cf80260d647bc831b20321b3a1d4c4e51cf60ea427d83748753005c20f83a89feb0be41218ff49cf7107c73d4f2586a6365c18c80011e493de61a980211d7e445c2758f2587c23af2778cf250e3e3bc20a9c5392766009402a9007078e45140a98f790982124c7ef84eb1d7e3d7aa0ac50906ae13ec675505b8642416c6cb53e186ca139274bc3a1083e3a5c9f0831ca6ab0d5c18b431189fe005c1884d0b8d16194c6854f5f85ce03547bb82f51ebd4096136938287430e84a4b428985124d540804ec581aa4d4481282fb1d894f96223871e89a3015426853b586320c841f193b4a23b430c25490068f470e543d14ea386ca0c722bac4170ae9391e16594328cd7505422944bd8a6e083c9f28ea32706391c15d868105aa34b48c784bd0cd5051e0a394daa197144420390cb081537de284911d1bee0cfaadbc50f227e111c8658406a727358c9c94bf180b2123c8194a1d81be2b92416c0e11545206e416881b143a06945f855b58ace2a7295bc3f50ace4adaad9c0db140156c62b395af81be2bf2ad6c0dd15f956ae56787f503462bd2ad4c0df01b627caad3c0d71501569620494fd890653f2ad1d3f708112d9606e8b64ab4303745bd559f9016567606c87e09557035c5554f4b84da357a2cec26d1d4a3d2c2ce518d946627cc3ed8a5d14c629840d1918cab37038444d559989ca))))) (q (q (q (ReplayFast.packedGroup 6 0x452ca89405f80be51721c5c7511ad50cd629882111d25042624681090a720e4c88d8335078a49ca084c43d2495017e084848d081214e4a0794432806521408281432ad205dc115805f07a20e2c2838ef70c063e341019684871705dc2468539281e102c2048459000613ac28993f10b56169c74b82550bf615f4258842c80bf14e4246956902ee5214115840b08121164a0780070006510ca0181050286143428483350662110c383838b23b60a9c7c686110afa4d3c12a83ed051209ac13e803f04fe547c69494a11f4e221c10b80930ebe1d2439180d900bd0426084928282630084a97410982125a0c9de968f042204c402792170e961d4612d8d288e9735acace41318a622f2c098825b1c62273a098c5311a910426181853902623b340bb848d290a40bc80f944328564f941e88c2d27ea26e4101817704561dac298938504d604140a190d50ea24244084874aa7cb407c830848d0a7244fc22193e4826304c464b92832d165a3ea1d9468ad174ef44e785312d165a3612d8e30ad170844b43968b009e485c6b5900510cd5a2eb45890ead0f14c4b43568ba6fe556ab44c531121e5a1e0f88d499a920582098c1310aff4184221848d227e407c29c830323b6138c97d4131a50640bca159443203e5214246817707a25a040bb822b020a050c694857f0a0a041420f813104125a169fa874b0ed604243a8568381ba2c029f2cef1096218049f285faad03037456f567f83e23e9a9bfc1f126fd395e1da8e56a2fb0a640cf917d04b159f610b868caadb34b48c74b73aada2dcc2888b4aacf7285c2af8a1a8cdf19bc7e652d180423afc1ac8013083650f401f86992a3e4b42b3cc39b1e1e4c42ab6c50f0a1a2d1a942c3b3250a36f22b5d56d0ad558ce06b8aac87bb14dc0f8839b07b940167e796330cf11bee108819d200a19e46958d3d05321bec9ce44e7876a139aa7dc55129f537f610b8dfcac433bacb10913aacef14bcb224f338d1234b4799496f92e215744b75663a7261b72273c4e7081a588ab24c0d7113553be1cd9648a74f07c475b51c58aba3c4246ac8d50aba235a8d5cced03e209ac9d38eb696e32dcc2ae8b70a047598c5b4444986963c72129c8130aba20420f0c2ff04f253bc00f9525032a064c85f8449043e47140f0902304a646ac67084d90c5153be13c94ef04aa0964b1b800700020a4486d82ab2ac647ec82784ed1b2e0c841f4846706e959bea83966f04aa4354134566f89f659bab3ac4391c1159ce2e78f1f052209529a4c2fd05464d240f1503d8396394c1e19351224640f2b38c6891a5a1cdab37c5bd089155b63278689069a0694ab68e8a87030e04afc566d9432284c7048a16a66f521c76c4ecf804608747674f4787763d1a7d9ce2b0da60a6469e8fb2a36f06e482e91b706c20bac27c93370a454d6e9ad8dbe8e23157c388566b85fa558c0d991fa8e230edc3888e20acd30ed47568efb231d529613c93a4a4db14cc36e86450daa1b9c10a876f24da0eeca5252f1a07a088402981cb04924bc40065667876a463ab32c42f1d1515ae0d286750dc615ac95956638aba2d9a7d0c443087a139401395e7043a031c7d0566181820b9ab2fd1e319e619dc14c815f2cbb096c1295653804e594a036c06d0546078ab2dc0d71411053e1cd81f119ea075c737814eacb34a9cb2bc42f2195595629d92fb230e50cc9d25653a196523cb28c42f2c99593e6ec95148d7f14cc35f918eac9b09ac953564b89ca0d6c19f5649887219aab23c3b51e8d59161da86429e3b0ca46e686b1081a1af478e4e0da642198c706564389ba136424c950e898b57e4223913f080e106c7c584c51ea959062af96029ebb09ac7ae563f874e0c725c7c5670ac22e3ab1ed38d06ae17b2b1ac9732c6a2052b1dc0d72c732ad42af8ab0ac6f51e412c560b84b243542fa5605ac16157cb0256359a1223620bcc17902bd41961a590648c970d2c32556339a7a35125bacb750abe2dc25becb810abe2df2b18cb5d0abe2d62361c4470d8644fa1a0c4470816101c9118f8b0682534c7be84db00420ddab17c19f1a8a3f1470c562d84220ed47bd562b833e08441da91a727761a042178d2d081611bc8c75629833e4d568d386791a5634f414c86fb1a894cc68538408a5cb14941f7855a9ef71b9c7bd50fd89fe0c5c31a913b1dd60d5ca6547a38f4635d277cc19725c90c5e21183171dd60c64260933087030d5c27d932108464d5475d8381063119960d18e18852b43f433282951df118d62118eeb2276445c31a560784d6581ab13c26b274d4f0e00980211f5e0d649e1833caabf557c9d3562584da4b9a6a4c6851a91588e20484072c4311bc2178d22ac3f3c9479555f9abf23baa374c3b50dd1587616c82b905ee09f279bcf370679586e1cd8414ac330bac79bc3b31e8d382e2998211076a178479b85df0bc6153c705918e9e6f0ed4108853327d207642ee8f368bc308442998cf31a6617841eb44f5809a13d2b0bc4092996101ab0ac04d1c7b003c71e47ed928a22cc68487ecac234354b08561384aa096415f961185720bcc134560f8aba158c5c7560d8ac6582e55a960981ae286ab03c25b29293c461cd8f10ac0b2ac406b8a16abe7067c7464aa781be2a9a19fc0252be60cfaa72cd8b056a565c38354df8866159475953a784aa096412d93a6a93b) (ReplayFast.packedGroup 6 0x22f41eec3dd1e365392ab6c05f2acf392c557556184220e2aaa8d6030ff1355617f8d549faf29644528fd70fbd030e061803caa27037458954e58a6e4c4435c86c11a7a191473854c58fe6342445c471589f20dac0098714a9431f640108a46a8e71ee49c68934a2a310bc8a85469926a38f43dc40638736018a6b3c15f1ace05ea3adc1f10eb5518e64a940b187e369c12d9689009638f493988669a3334648ac53bd8d123f2225ed3bd242e2abc25e93b723315046a0885651bb112f690b8aaf276e12f49fecb1901ae2a0a25ecaaf1b6a09aca0585d5097a4fd606f8ae6897b037c1dd84bca77b485c5579391276f3d9c24894c527670adc97d954a8b5f141c2d7539180be329402f937f81b629e2730c3bb1cc13dae2178f6b23394bf61a58f1d876a14bc78e529992aa256c7048958826b036449b41078a761bdc8c382b5274a50cc0268135020d4a3e2ae9602a4fb14dc466468584aa096412d829902be1a140ec4d8b82ee362c573526b8a6e07626c5c6f729ca55846c5521781ba485606c89fca387142427d8eaf06ae587c211841b052a57642aa83eb1db23c1c0008ebaa347111c89f9449080e13849fe8f7ca26f037406c89f48eb303644fb474781ba27ca083c1070e8e042c3ac50e9a72615748f150d198de15746384d7b9af64162856c53112d515ee2bd82569ef733a47d84e4b81ba2c3a2d7c5bd2532392c2d74f2f99fa1e0a3a8d56d0ea12cde0cb8b368e9f067c65f4107821e041c3a74e95841e14dc86386591a5a0264088837e9ad3141c8744b7b89f60c6259dc0c924492ce61de82171ef525ae107896a966f003c175917924fa132490a496b833e38c47e7825b1ad1233610791728ea314dc863474584d6350a249c26b04b6370a089c1f11d290436082846f0226044408686030c0242b409a874480bf124ca4287510926017c817805912be124c817805900be233459c805f092640bc59b848d0816259e2179252919b017c249902f166e0164246853902ee44fc54f8b3f0a6209b49c1940305321c1a3a8c05f2346124c24688cd081610bc9298750919b1d444668493091a102c221913f081214e48ed8d290afa4f92466c05f1e5d1d46249805f28564eda249c75100be44dc868849316751d4602f913721a2133c59d405f8ea2124c3a8948500be44dc5bd47518ea2510c02f9137099e2dea2bfc5090afd1d46267805f226e470c466928f0ea246ac44247518ea2235eb2488b2919b4a3c4668967110a07c42bf90ef0a1225aa466c48d0a7205dc90b88cd116644fca01870711ae14c414c9024a387017c89b926b238650acb2d528f919e485c4b4526ba8762d4a927c493099d44de89b8493099e44da236c30b061e0d0c206846ca26f44dca3144938926493c02a830324d60adc97e8daea4e7369c7ae8db49f571a047d55253877a386c391524b8762135c1ea44cfa49e01642498539056e492c2678602a49736d415b8e790249485e0f885311ddd470ea1d8aa2a2e75a346b5513787ea43423a5c3a3002e013c29c830306664ecc3a595db05f2034c8e1474b809e1204ae2874aa0270d2c80947238d161a04391510784224bfc7488e1ca1a3017c89b50c78d021a2c9c850ab817e07dc1274d49832e3eaa03ac0750911017e02f944328b9027e02783a31fbe451c69f809f2bc9017ea1d805e99cf1a2c340821119ce3a440c0405f80be03846a44f278cea1a04b004d49a90a03646a44889841602ba02fd43b00bd1ca6246913a80bf017c26ac0d91279017eaa8805f0ed64dfc06c806181ba27ea02fc4d50a72038402f917300c2222487f8cd50e52223266ac539091a44ec66a47298e521f1a444c88921561c9a030c4d501c2017c7938d75073a3ac425780dd218e254a02fc05f0ed655440308d9581b203743e9405f81c2017c29c876b21a235d475890ff095e0e748638d94a1a3135406e91ab1175431e246913b20c251f4265c4cb220d1356a1d84d4933b0d2c809912c89ab431c02f84d501c203743dd819d21a22674393888ca297485c01950c780be038406c90c721a2452a90bc64d0ce24e728a5c8a700c2292a868d061203e10bc20691889a93352452550c780be135407080d90fc21ea43ec8751a0c20ef410b81f1085e431a26ad43b00be038426a875121a20374b148b16a1a31234205840901b20374217840d26d627ea863ce11065a09ac356863d04a91d4626a80e100be1d44a345057885e10349b54751a0c2407c06e842f081a4dac57244d581c21d4418185391bd637b4a2d848d2202102c817901f2ace000c00384d5218e0a9c12a81c32972564c9294eefa70a589c74a47518ed6038402f853901ba3bbc4a9848d20c240bc80f8003000e1164a0183231dee17ec30182a70386415cb398750a0af15f46944eef8ed6017c29c8eef091a41842179403202f3bdc3018f8d853238e2777c76b01c2017c6cac20f077a14c4694939304b61adc37886dd2d0e0cb42a78591122935268d588a699ab4beca0194728ed703743afc0d913e11d467778041251e149a02fc0e100bd1d2e27084dd002e0e8c099901689134b840f341538a72401c24483c7218600940a9905706751d262b28cd48e4714c49c845ab802e0e8c7ef914709f6365418e45a7842255e21e8c3d109d6434400b83a31fbe36548a343d1809e13ac8688d511fbe)) (q (ReplayFast.packedGroup 6 0x9247fa5031802e40c28d6c4eb28a90cce19992269b0313846c051178846445a139c2732a0d2e3e12e91ac8e9708f4a7845cd85f24f42255c4d7095506de0db85cc82a7054c3a54b7d971e2df213dc27b2c79183e97d860e85a30b4412b42958a120a521cec39d27693d162848f44aac7087cab14fef87e23fbaa3fc41b28fd5ab628891548587123c16155199b1a5462681c4b71a0516c62d8840a9baf13046eb531d80024c720abc4ef02ad49fe95b927e87a3005c1e851b78a1646da914c4a724510cce180833281f7143c07d5569860a003266fc28719bd4e6e29e9568a62f0c146ac440388064c5a2cbc50b0b2d4a562999294a64f0b3499344ad873a4e6a08cc4ad023101960ad8064ad574204a2593bb887a4eea9a2ceaf0a123c9414a844313dd3c9627d850926423c924f7d345000227bc75d534586ae13ec9a28f06a82b142414a94151db20bec2e7542195f6508457e56a99572035c50f56a79296035c49853e384d20b1c9f1540da4aa50341708d00aaff57e4abf8706ad4b4a9c59256a38566015c8bb95291ff20474201863705924a2413456a18d86468ab4fc0dd15b55a767dd8ad894872b6c06b8a42ad372b3406b8a30ad33035c5205697a9862abab4acb2d254e2caab49c0d7149d5a4606b8a54ad1f2574953895aa657035c51d4f039e062ada375c3bb0dd63a44995568b88ee0a7c715568981ba2b52686c27d1a194d3e06e8aca895712ac9a784089cd339a4b42c1f12ab538564ad80d7128128a606b8a288dd714dc24e86eb1c295a0e2ae8bd8ad032b24b2dc0d71459592e135842f2c93557c9538b272c57035c548555f964a035c54754d195ea035c52e4ebda19610f401385111d7a50c6a68847f29014e26282853f1b7d432606e8ab69d87009c2888ec2836f173c78f81b728611016272847f080a12cc825508188fe3c6280dc47f2036412a078c0f101e61272792cea11d76108c2218f2507a541e61dd93889d873b0c75d8443219241e41e983e521020a526bdc04b09ae04b423f904a976f502caca44619c122eda086cd43021a35ea04ec461013a0ceaa31c2811c314e2e1e18ebca52f014c94b53558fd2531c45752d59a121f72773c26b271523a64758d0910811f8e4748d09106d05ee4548d090fc50196032817b01ba596a032c17b00ca1a169db84bd81ba2aba032c17b1dce0194ad3417ba5aa05ec03284bd00be4edc55793550d0a0364b1589f6a6ab57ec5868f3315c94b567738b189cdf07c4aaf94e49acf3bcc96a844305cd05ee0bd8aaf276e05ec5578ee700ca592c1088da71b6a096c1359463033e359a0bdd3550a5e59240cf817b097a1a1606c95fb13e105ee108868504d639bc0bd564b897a3b9cafd8ae2ac93019406c89faa6ab592c02f84bd2bf6067c9aa8ae09cdf19e469e8d2b1cde057a939d4db09c924164828d0910b93b9e06f96491dce5a0403284bd01c22abc0288d5524e61ff2773cee72d02019425e88c301c22abc6d38db5056e442c939825b04d61ff46e1801d001e02f40cb923a9dcf3b9cb40c0e12cb72abc6d396071b693b9eb2d806515ea3b9c572565b80be2c3ab25c06500be2c32b24d5fb0979591645e8d090fed589e0288d54a9cb33e43698cfd1a7a39c2a62c0db13e93b9e1cd94c529ca1aa4773561f882a13a2854c3b507f90f2e6b490a90d8901961e5940b07964edc03253bb8a12110cb25539184220ed49dd44b185d60d84258406580ca4e4425e83cb00a201946aa961ea72312f41e580511aaa4e426f9c5371be556762f782fc80cb567403283cb2c3f49ccaf2c7e101ae1feaacec06507964e469398e1181b6037c3e94d1b876a084470843fd8daa34cc35783fd06590fe61fd84011a3501969c883cb097a01941fc84bd079636d41358da704b6370c0cb959d2bb7576c45343f9897a0f2c9c88065097a0f2c6da826b1b4e096c6e181972b3a026a032c05107f22bcc15b839b00ca371e6e38a4aabb7035c46055d981be2262579ca5b01ae2bca032c1f129ca5314237865300ca048a6e3c0d715c50fe6ad48da704b6036c1cd95d903e253941fc8dc6abb3037c4f855c581be2bc2acec0bd001e36d46d38285003a48eaa98cb0b01ae29d21e5c4bd2bf60f2ca33805f155e392c799876a87970f2ca33805f2386516e89b8aae9a1707c468593869b17516c55743cb897a57ec6c594670796017c55780dd28d63ccc56e54c58d1619d4a984d8b897a57ec5578d8b28ce0f2c25e80dd1e660c1478e957906965312799c537076a3ccc67355798a5e55b627396449b17519c1e5805f155e03746c593372ac21fe299bc83b1ed73c9c34486a91ed639d2793c19d1e4d362e02f8aaf097a519c06e83051a122b848d588be82f309ac12c82550532096c0bc8cf287974cdcab683cb155e365428480dd2ac2362a785c50927c23c2c19f556d897a57ec1e59595155e21a406e956115c54cde1e58aaf097a57ecb40956101ba1fda6edd683155d0f2eaca84bd079655b4175836122f231dc258c3c30a120cfc2238f2b08fa3c64258871f266e376a38fc5fb0e3e1802ab6cb5f079712f4afd84bd2ada1424175836122f20f0c1e59579067e10f42238f2b08fa3c642589593ace6476c2768ceaaaf3565462084bd298e565455780dd23562302ab6caaf2ada565425e80dd2d062b7c1828d091e37) (q (ReplayFast.packedGroup 6 0x1cf27d6ca4d2bee52827cbc4470a1a0d0420391a32d66106c9348f550ba60bcc8384f5d92d62bd271ec5370a6630926c9c077227e14341bc8eaf2346111caa6473d86fe1aec6ae809901e603a439e45e384da05dc18086d51c3233a40cf87c91d4a00841088e4d0bc6267a6c0d1771eba4952370c6d50dba33a433b80dd1d4a2abc10591770dc24c9232dd10b04d101de03b91ea8bc7015ca5a43d78aba5af203bd21500ee0f5c297865b0bc635c65758ac912d62c922f1c52f0bc5196e1eb921500ee5a04625817722ee495402b961f04b609ac71e94ed292a21d21f2d6d915d50f5e03b921507ae3e5c29783e50cb62bb44b58b268cb714bcb48896b2c550f5e03b83d7242a05dc1bc865b2d6a18d232dc3d700ee48541bc92bf1ae2364c32d85631659196e746865b033e2bd26b8c1771ae20374557940d22ee0acc02b961f04c209943838e3d204e4d5c16e93f91ff21034237967d17a62eec517906d105135c6136817701ba2abc8bb80572c3e096c71e8df929da0f9443b407780ee35c22f1d6d901ae083c2f18a9c9ae35b3c59544f581b22aba03bc379242a0f5c18085690a1214546b88d8100ee13d47cbcd93066e2cde06b8a2e89eb485418084f507ca2bb457e8a0324fa4e54a1a80d9100a232c7d68aae89eb0de413683372d2249f4718938504b607c406b8dc311622cdc3f5433784da5b9a03bc3010ad2142428a8d711d9a13e40bb8f971b2609b406e8aaf22ee0acc92a80572c3e442c38384f526ce0bd416e82e124b207149929327252601dc2db85771b62101c19b842f0126166cb6980f70ac620a27cbc50906023b347cb9219155e0eec10b8fed1c8d48660bb917724aa587c12d826b09ea53b41f288049f2f12f413684f90a120c04766817722ee0accb0f825b0e0e13d4a768dc305ea065c9498577080e035c21796ca98972abc5e2c0dd2d7d128636e93932be631321ebc4a107ae5b3c56492150c3f312c59744a1a42a0f5c30f8f970a5e2f14250826b04da095412d93a30dba19dc9c9815f033e2b927cbc1771f2e5ad455780dd1b253e5e0bb83791f2e486427584f125a2503455792b92746580c06c87d2a43305dc95c93a30daa33a4abf8aaf01b248644fd4f9782ee2f6606e96b5155d2f165e2855d0dba4e4c1f28bae8c3f2f6490a861f1b270f945654bd9a42a0f5c5ec852f094209b429793a31d1a1b740cf939315c91286b7296e9094225ac2b18cd69adb14146c94bd9a42a0f5c1bc861f257235b49d1865a978b0de45ec8bab178a4e4cac24c4b964a2ccc0cf855f2b11196eb018e8d1e22067c46196150ff912866a38e19033e312a1ebd215052a0f5c250965b0c3f538ca1044a188f22b221ebd4e3242a5b8c6b68479165e2804599825d0abe0eec10b83d71f2e15d223cd4e307ea4e8c36e84e90cb634b41dd821707ae416473080991fda187c250811108f15b8eb7196ceadd7157c54e56e3a9c64854a10c26d2dca5b8a6b6c2172841178e1dd85e10ea2529c2f186451ad95ba662c96e78ac64f22b72c55d1fd15b8e1f28cdaadc3035c53156df81ae297ab5cd6c327471574b5c5345a01a31642ae8c5aa01b158c2af8c5699b3158c66c4d819e4a57e26b8c52b201a13da1f2c3bb27450a569a282951b0235c41f294149bef137426c843d1bed5b769538aecadb7035c3f454a787761b0437894a720b15b6606b8a52adaf035c52256d581ae5b4e9538a2eada3035cb65d2a70fd55a569538846a42b5a549db8aaf242a1a14b4ac68d0a2256dc8658027291e09ac21796950d1a56dc28890cb085e009ca47826b2d965b3e06b8a94ad9b035c53256cb81ae4a9c54b4e4781b2280a377d2a716591b8e13782752a32391c17e451d8dc61bbc28e858d0a9d42cea47826b2166382456488c907ba2baa90ec55f24395b26829911905f95b1e70492a719b5437e15980571ff2446486f56c59c124a9c59856c39666157c597422d85f208b2b60c9b31c1226c2b5fc0d9140159b606b80dd2cd95af62b189e6ad772bec7048af8ad73158c59856b78ac62a6a66cc55f19b1461e28691a283cb461c9d282b50dee099c1328707009a0bd417081e4a14b10f485256b5a81a13c4abf56b38816101c19c84a7090e3df427283532379195610a8654ad33158c942d69915b12d36b4f8b4c96972d2c06e8ad88fe3012c71e87f101ae1f5a731c4071cc60ce2262d2851a650d062628340ad630e5469d4beb97d6158c5f64c13ad6230442b18c12ad63157c2ae8c14ad5f2e7c2b18b9caaff0acc8bb92552c3e1c1c88582e1242255fa93ac1a524e958f6a06917724aa436c13b93cb1c5d587e159917700ae52d4383954304c6437492c55f1a1a609f2a5ac2b324aa06ac383521d87361b4c68a8d39243a0c2a9d9c39b2c3d46ee56288c51cce2b9a859cac715d2399c4634f4581661b4a375c6eb1ecd3ba6a5a8e0781ae037450346eb9c0e12449d9468d947a035c56a45978dd608542178ee90d1906de27e8509035e46ec0138597032242cca2781db26ea06dc7a2852122ba098c98f55079d5e53c6a27850920a2468aa2ac01520a13b8e1cd8ee2a52b0e6c94a406786020084008806700194f4690a8aaea76b5a249db8aae9d47004c7514e9788363a5a9a2cd4b2689406e26b901a8d87141c361431789fe0c5a913c2872be1103e2b0840e9feb) (ReplayFast.packedGroup 6 0x2da624792b1207610223b3d0ad17111d963b28563066e1d9a5a1c48f00b2503a3b3d2c701ba3c345a147658b1608ac6278bed033e37e49f7825b04aa095c16c8ef704fa0bdca8f828b05721d9c3b2848f00b21634a07852b1d1928ce5d9897d046e28cc640833916d22bea640cc8124ca2b7429a8f5d159d2da629e940d067203745b44c81a4ca3f0429a80dd1902513489f8021091e20244668b4499032fd44b58c809f83308c89f848f01ba2d3a519ca33176625f411b8fc1213e4e6c14c846f1c562bf27e0c7b324ca158c7e085350dba4e4c5674fc197ba30747e08fcea4cb49946124fb3853211bc7154a33976625f411b8a330a7a427ca06939b053211bc06e8e2b16d528ce7d992650ac614d436e80d7272628ca932cbf7215a320a7d9cbdd066e30925d9c97d046e009ca678bb3178a0e0c5c54bb3804e1444a47826b219610bc1c18bb3254e398e7238ab49783009c288948f04de427cab190549767144406e8027291e09ac865842f254e0e0cb04498fa54e2bf24bec237249e01942718ee8905f4fe4589481f81ae29223d2c2d315a11b0e2b1826d2a7d0f6606e8ad087a7035c53b42bd9962382465d423780ee49949db823712fa2afc5d982bd1732085c1e98bc70a1a111ca2684070042103440f95f52d422f021e9d3b7066e2f2215ec077276e2f242888027299e432ca479651178d08de93293b700ee4e5411b82bd135225444e4898f1396111ca26852d080e008420687c52c06157c4e386c3138648d449b42bd846e4e5493293b700ee0f4c29682bd16262b44a26821700421fe46b588cd04b645dc57042bda4ca4edc9ca823707a614b403b82bd07b24fe428696a1088e101c206913f090e513401082172c7a1e9446680d70fbd1e9641d95f518690f6603b9265276e4e5411b82bd18021434223944d004220bcb508407081a2fec91a8a3687a701dc15e8cbd18061434223944d042e101c010840d10ca57d4b508cb0857b31c45f78c73289a085c2968021109623346b58c1904b645da11bd39500ee49949db858b046e25444c789cb04da158c29692a70bc6580c21791790f8908de03b927d00ee08dc5688b152572085c2b192d0846f01dc11b8509057a0cdc169c0d7146d0af66019421196108de03b93410ac614b430c83371f7633e436c87a50d5233f43808d730dda50d413592a70b3210bc2058e63289611bc24383b307a6001c71585e51fda15241ec82d3057a082caef82371f6550d612c925505321dbc5f054219bf2067c12d825722ee0a646958c3ca4fb2bc493e8beea72b009ca678077272a2c4c01394cf00ee4fe606b8a7ca72b009c288948f04d6432c217807724ca4edc9ca92a716294e5686580270a22523c135842f00ee4a9c9ca53df8aba32ea9cad3b726814c9e06e8abea4cb499455752d19d1a580c7f6819f0ff20ecc1758b0ca50f03748c3527d866e31ca910c0772441499603b8e4aa433306441d92ed1869485682a909d04160ecc7f643839b364ac424790cb1b7e1024221838327ee40d28f5d01909c947a61ad94fc9e1b123c95883951e190ce62868447227e4a1c203848320fe0ce47be8e04a3ab511c290517f842a3872271c48d0a720c0428880271b7e45fc830901f0e3e138c9f25187957e019456850b18a22009ca4790b104ea06a27c7cf8f04b13fde26f91c91fed409e91b91d49f1f41340904f55ac3a584412a498b9366262c4d6826d2d813abe1368e089af3102c9ef84068c2b18542ff46298a6e307a202c50d1d5e0d0428684471dd63abca26913f080e001c243841b080a3d541a994d30c5249a417985d280ef01dc4ab807723d1281609382670a02095c16c8f8e87af0f5c4f4855f13c916d6340868b1a2501de29780770a1a111c90a83bb042e44fc23785b506fd11e6a2784470a1a0c04205840720a211e48e185030836281223cd44f20a2461a03bc077276e11e49e8475f8ebe2a8a23cc077276e3e1c90a8077276e11e20f2c53b03ca595223cc3bb01ae35e450a407780ee0de423c8f97a89e4144a838f9688f301dc90a8479024e099c12b82d90a0205dc7c7c27d05ee4d5c9874069860200841ac8de90e1600341f680691f1d38be1368e2e88f3485429784789f0f035c754c0dd143138be06b80dd0e7a4f2450d4d9381ae1cf223ccd9308f22caa6c9d4212d9d322ea78834129e2513c8288447080e51048e496b321b64994717492da9ae27ca3b1d6e115f51d46645855f191d1d16b498ae68e7b1574b5b45b5a8a61aec30b8ce90e8a16d239cc1731f0e05d2086c0192dad01de90a807700ca043439c8946821b1ce403b93b7242a2abc03283bb1d2a2ae429d93a5056a1bdc135804d02191ce63428077a42a0de403b850d088e513489f84070042103439c8d930682121cb1e8f971dd61cf43a8897f128e1ef4836892c8ea3513401092150ea225543dd86fb12951d4690a80d7127658a4498473d9266035c754473980ee44fc2378447080e143490a817706f2364c1a084872c7a14bc115943d0e720eec10b873d0ea22ae239cc077088e0de46c98f971dd6101c89f850d0682121ca1e921502ee58f4115852f289a00840e490270f66206c39c876301da2b7457a86fb0fe9409e2238407287a103489f846f289a00841919027234625ac93e87fca3472b94afb87f2a04f035c7d6820f0776)))) (q (q (ReplayFast.packedGroup 6 0x32ec61e855d0a62351a2c1c4ff2bf2108c775911721490dde06b8a24836b03c419c8077064606d41bb84051802432c9fc941286ef03c419c81b500ee4edc557837709c7381c8c343778672009ca679512867312b46a5957d08150a567928294836b06d403b8bfc846f4edc25e9186836b162c0788077036a3b0c03b80f10a2257e48658027291e4134137826b085e162c11b96a325920af695382bc846f1444afc8027291e09ac865842f0b162abc06e964925725b120dac0270a22523c13590cb085e162c8e193b72bf22abcb2a80dd25922c347048b1081ef0a7c3b740f1864608dc07880f7036a26144bc84472b6e0ce4a268637080e25d44bb8021172e25fc20695f50f7906d607b823701e206d419c895b0a7a503419c9190836b06d407b80f1046e17ac1bb848f256201642c1840b227e0494a0789db087a110c4d182990a56067c8b68f1711290dde0da8177046e08ac078897d01ee464c2868447289e513489f8637080e001c010847b090610340e487c9297e534c7be834306ee0fc4702902b110e080c37a87b30eb906d607b80f1046e06d42478383227e264a0dac0f1036a56dc4a441b581ee03c48c940f7846e03c42f5858b01ee138c02f89870c4a178c466861902ee25dc1158211036a1d5a2f1c23701e203dc271805f130e14b42b18f0d12f106d64af81110369138e07880f7046e3cec4ba85112196138ca47842f2c9a261a07bc23701e203dc36185e3119a1cfa2f1c6c30ac603c42c5823701ee123c95880590b0610241ca940f081a14ac71285e312991cfe2b183010a5a580c67c8cfd22ea4aac9d3919f0fd91b0e07b897d046e03c44da86c312e6123c958840927360e5420693ef12ba0c3c7148ea48d8703c44be91ec81ef08dc078897d01ee158c466873f091e4ac402c86c308120e545f6940e919b427c7d9939a8e7f03dc39f88cd1c5611bc205842f254e09ac12a825923a22642466c299053e09644b0826b2cb11cfe4c485112ca503de4ca838323dd03c611b80f101ee1cfc466848f256210249cd913f072a10345d68bb9061e1aa439148cd81e203dc39f858f042e2b2407b80f1046e111ca268637080e2aec0108ac3081a57d43f7458f81ba163a39fc2370bd603c407b873f119a085c296856327921b747f6826b27260ecc12c8ab91f661a7a466c05f0b161894077c52d01dd1cfe07b823700be03c42f5873f091e01649cd8125281e2ebc56582990a56409239fc0f1046e03dc02f857e8bd7050c16e9093029103be136856302ee085c30c8d430b3a19f42178d730816101c23785eb0532095c84f94b904561cfc077875681ef03c411b88cd01ee2e7489f848f1dd103de11b80f1119a2e5407b8b9f1f761aa459f8b6916692cfe07890c9119b08dc07880f70a22009c865948f070610bc135857f254e009ca6787679592037459f457fa69e2d0207bd24f09c62adc06e8b3481e308dc18080f70a1215fc31b858301e214f484f939b17823b3414c846f0ece312c7178e2b16591d9e5a58e2b169903c611b80f70b0615fc31b80f10ece2cac5c385312726233436e8563156a20148d580d9004254bc44c4b8795da158c29682171fda580c1d982eb0fe51d9e7c3826d0ece5504519c0dd17191d9e19b8c148b934e4ca8e40f1846e03dc2c186370afe03c42e48acd15b22a8456d8531053e158ca0c45c98b0618dc284857f219610bc2e48765ad7e2aca2e4c027291e09ac37745838c6e142424792b100b2366c1c18409081610f4221904b27ee45b4971872d2a8659cc2e48255055a09f2078c63701e2160c5a546c3846e0e0c5f946378afe1424223913f080e11eca5f94d31efa47a22c1c027299e3e1a078c1430afe162c312858304562d342b193130a6a186410a86d50eae1bfc07845838afe142401390cb291e0374217826b254e58221adc3bf06b640d207bc23717661b0c07b853d213e503419c82ab16962f1429e940d170e085c7e792570cf207b469e93351a8a08bc12d82fb1bbd03de3618a33176625f411b87650ece03dc2c1848f00b244fca07852b1ae1160e11b897d176628cc36187650ece03dc2c1853512d618dca268021119a1ff231bc5351ae1160e11b897d176628cc36187650ece03dc2c18447289a101c010840d2345160e5ad84a181b2294a07bc0f7091e4ac402c8d9b0812102c89f8395281e1034a49843d08860c3c295904b22da1aac25086370e5a4e4c2c1900c81ef08ac0a180f70a6a25ac06e8b87119a5134010880c81ef0c8c640850d088e513489f8407004211ec20694bf29a63df4a1e8fad06ee0fc404980f726dd320606e8b5a8ecf1b0c5d982371dd2123c89f8c0c8ecb1b0c4be82370eca32043b38b2c9903123c89f8cdc8ecf305406e8766982b03745ae47658d862ecc4be8237182a44fc2478b4c8d872ecc4be82370d86427c9cd829908de38ac84f82ab0a7a5034731853d281a2d342c580dd04da2e24a4a92e704b607b412a933523e609f2361c7650d86158c29a96630eca1b0c29a8563046e28cc78687650d8614d42b18bb30dba191410a900116911b0e11b897d176628cc3618b2c8ecb08dc4be8bb314661b0c57685630ec92fb6206852b1c491d964be8bb3159a2bb4572819f0a5a3a32361c76517da1b0c29a85631e1a381a312d2d7261618925f6cc0f1d4e1a0435480dd0ece) (ReplayFast.packedGroup 6 0x538c78885630aba2bb462c84d581ba13524afcc3d2aee2b824a4c8f12aee22e24a2cc252aee2b72443c0dd155e4edc59b47c98ac61cceb488aec8df31a8437c87390f92221c39948e9966e2b2a399cac50e662f52443c1f1274e158c669962516591f265d4873f989231540cf856319e23a3239cc0650e5b4edcb4b46f98d4201a4a63802b06021be4474872d11be22d4399c56325551cb649085351232564449046f980ca4edc55780dd11691a8635084b50df11bf69538fc52081028e1b082eb22f214240348025291e06e482e86d101451be617583b300d245e42588509298e0c048db92c90a7e3b346098bfd11c63fc45f946a180d2531c350823717fa5214306d2c517ce2e6c4718c0f03e2158ca8e8dbb0c8a497211bc0690a22183407b8055078e08da350c3790c1a01a4a638bf311c62f9c1ee8b9a8c1b01a401283010a22432ca47935901ee09bc13a84df09560bf42f58d6d08fa55222f5d4c90842549a2e4c6dd1ac609b46878ef90b3508ce0348053046600941e3853d2186401c88e84830d3a0ec406282e689ab05d455744b7802a4a6a1edc52f17f90e068e1838086bb14bc96d410986ba042214ec52f0a5a300a119cd5500d1068610885370bc233e46a68eb70b4e1c0415d829d046606842a586a10df20f6a1c0c069004a37dc2848135286214241c08069004a37dc2848135282a3aea25ac069004a37dc28483c71cca3cd422195be88f318645fb4467a83630e2223c06900aa0f1c24692a286bb42040348bf1091e4ac407b833f1b061022084c10906b9101630c9046877f06ec6ad40f780d2009407b410989e201a40128055078e401c88e838f0212120c17383ed29fa10f420e833b08ce46b21aec06900aa0f1c8a28e6509da110c84b847b08420e3425a9288846f11ecadd41b78a6e0dda0bac069004a5aaa07bc0f7289504d6012938a81ef110c21e806906ba0cfa078c39b1be654b468540ef873634ea051c0a3008901a607b83bf026a01a419c80f1213e4e6c11b829908de05d407789711c5625ca0bacab51c562aca077c06902ea03c409a83bf01ee0ce411b86250bd6582477480ef292d03c60ba80f7077e06dc078840512c225bc4a28963255625c2202c175036e03c41df80f7026a10145508ab515462acc29685c8880b04d41df80f7080903c61df8135140a03c2202c0d72cf6286450392ab141105d607b83bf026a144401390cb291e05d4217826b080a2ad49538ab2880b582406b92a7143103de07b83bf826a01a419c80f10a1a111ca27913f080e414423d94bf1efa512207bc4d5026a01a407b909f27360a6406e8e4708de037406c8e2b140103de09a810501ba1d7c72380f70c8a0364a8e8a00826b01a4a1d9533026a4f9214ad6dd15d508de034805b0a7a03c424792b11b361a7488d9095078a412c25b83b083cb32247f68c86836f01a488780691b3601645f892b1091e03c421e844322da412c25b84e5077e0fa419e840900021cb439c4175870601a209ac069091a510c29c80f1060214046ac81090006418480f93e10e3e18342be8de125de05d203bc135141d01a691080f100ee06dc00c850303ca1064a208237261a2c4412d826329722c4c14a840d216201a45868ad10ff23a1c0d18f7b0df90d0606c8a0e83cb06dc03b81e527f208de07884790809079607881b70a060064a208263216201dc2c5829503ca5ad40da41e583ca03c40db85030032510413190b100ee006420c875d0a064c34206944104b60ddc11b41e58b1603c40db850300324c34a2094b900d2098c858840d04b6106403b91c303ca08ac9db8a0f02864b2409d82370aba3de4aef8732846f1b746b1929d17fe3f445fd41b780ee2c3c078834100ee08dc0db84fd0a12322c06b8a7d066e29fa361c0d714b106de0788341036e01dc568807701e20d040db82d2868301dc191873f0f92221ca0986c31292143489f8341080e121cb1e46c38e7e0c8c03b888728261b0c4a48af1161a2b84107944d080e008420695f50ff12526443873f00ee2c4a443c7c90e7e03c403b8f9727f11f2639f87c901e201dc23c8b128f9301dc9db81b48ebb158c9ef473f80ee1cfc3e492b90eba1fb62b18b148ebb1f2403b80f10eba1b743698d630db61fb41358255024e096c5888b0d25a627da3f6cd430d851f2603b80f10eba1cfc361826d0f923fa42b1855d196229fc65d8d5f20a2004443247c98f9201dc295940d03691f2639f86c301e201dc1bb87c90ac6157461e8cbb04ce38c23e4c0770d861cfc1bb87c90dba4e4c57047c9866e4d023aec07718d91d5ea358a0e8e7f1b0c2c5817701e201dc9db8a0f03ca037457085311a524e4c13391e30deb157458846c38d8603c403b82370dea3e5c60046f580ee56dc41746c380ee08dc3d2807701e2144401393752196523c217826b04ea5b241bb82bd0bc74dd4b64853f262d0dde29892c0846f01dc9db9566836b037450740f181e20ce403b89c501e20ce42f181b502ee03c403b8237178e10141bb91868c6f0ddc55f4237836a178c03b823717920cdc55f423780ee06d40bb82368bc703c419c81b500ca03c403b84050bc60a540328cbd195e160c0cf8cb90abe43e22f1c1b500ca03c4202829500ee03c40da8065080a01942c185e3161a4ae49d182172281178e032858302ee09b425e96b5066e)) (q (ReplayFast.packedGroup 6 0x512c217867f12be067429787c91d191ce62b1833488c3158cb01427f86f601ec0bb841508e2118413f81b70e7202243cf826d0e7e10bc203840d25da28a23cfcacb0ac6053239fc26d25565b4c2b18d5f17a51ce61bd807b02ee1054238827f036e1ce4b0185630e7e035c37d8b268e7f1bec548473986f601ec0bb841508e209fc0db8069004a1ce4217840b080e11bc6eb84a71f1601447b0801b02b2560c21682991de60cec1d982111c5634bc43247398dfa20143fe8563033e0844953826b2cbd1bf613696d084ff0dec03d841508c21cfc13f467f8fe609b4b4a447180d200948e992f70212006c08a910f2b4a4ac2230ca2100f60dec60f849f082a14c40bb881b00d2009423080511ec2006c238826d0aea10bc205847f02b24a3c70c85bb8ac632322bac26d1a1e19fc37680d7093a299224fc7f501ae1f6a230caaf08c20374238c6fb15e9118606e87f4882b1ce403d408981121f5213fca1f10322e9c7a58ab8829b1b749558d632a122b0a07fc5632d0502ce3d5880527461bf203dc831016612d41bd846111ca01a4012850928964eec26f84ab093e251407f8ee91ec205d423f812f0036560c09682ad1a1a09fc51e8069004a512c217896104d6095412d95830532304c31289491486053406b8ad10f3e2b5cb4e8e2b041a10542ba8cf308e216ec1cb860900f525869538a42928b20c47b948e5ad3620c6059846100d20094284944b2776523c1358275029e04bc4188aae906b4a9c9a1483180d20094a25842f254e1c123f8cd9327451c1606e8e46825f014423f82a5025e048a37cd6cd15f91bd627c842104ca1622350c0d715b9118603480250a12512c9dd84df0956110c6fb8f0b08fa59ccaa59549055e053c68682fb2a3e476c2769292829f1424012948f04de489c17e821d295902ce0598f03029e02cc350837b070606dc03480250a22523c13590cb085e11842b196d301ae2b2a230d6d30db2035c376849d1595053e05993b7155e432435093b7155e02cc03480250a22432c11f948f085e09ac0a786f50aba14c423046f581ba2b1a230c069276e0cfc02490cb085e08fc2888447004a523c13593b7155e1b742cd80dd2b8e42cc561414f976a14c423040b386f601a401280b3078e52148e98109070604545f8848f2562568c19e41159eaa560a059c6a106f61bd437c870512921fc44a28c1312921b7436986771062053c41a811515a602cc56b414f83e2053c7398bfa906b239405988e0822b252460984e91a5a1aa403480252b060ab41528d0d05f608a408a840b080e11bc816840d2a46456c1d9918f17f504564a48c1309d21aa408a847f081210348ad932a90631b4c4188835171e1f5a4a2caaf01ba25124a4c53527b51fc635086f50df21c141bd8069004a3ba40288f612102006c0ac9081022a1fc20acc069004a102c2038dd7083a139493780c1015a0b748168706822b01a40288025087a110caf384e5018202bc05682dd0e0e08a408d811505f608ec204808504fa10341ca82551c4a096c2b181591815251656d968b15a11c1603480250a22432ca47842f036e09ac4a287052d8a5a945934705928a01a40db90cb004a1444a47837b11ba17ac382964b034a25242b188cb1be62c524a4d1bb0db9251628883011ada12f446ec069004a1444a47827504de432c8408fa10f6f43849b8470580d20094288948f04d6432c21796cb155e17ac3828e6701e21b742b1886481e314440784705a54e1eda2f5c069004a1444a47827521960124415870509be12ac2f546f98dea3dcc03480250a22432ca47842f04d6263c03480250a22523c865826b085e4a9cb6646f58d424edc37c868515aa01a40128511219608fc19f948f085e14c4024826b110e0f7437a94e4910f230c70488c6905701a40248025087a110caf3966109c9207e03480251acd0cfe03480250a22523c13790cb088636340a2843d0e0a546417e82510596552c23e8ef5283a0cfa382c025043a1d2ca5646f980d20094298868515ea2b3c28890cb047e523c217826b2d7508fe03480250a22523c11f90ca8d430dec03480250d422e4c5d3851121960e0ca47842f174a09ac2978e09254e2eac11f8bae8d430dec03485e10df2521408486a10e0a0e0c5f28beb1e8a2fa21c1c069004a474c1e3851121960e0c86084df212d1c162959089258d1be61bd8069004a1be45668ae515c21fcc28890cb034a523c217852f04d61a9c14a823f15d11be634286f90ac65a4237cc37b0bc21a14350881f0a5e1c14865842f0df11c165f28a3124ea194436e46f98dba19dc37c826b04aa096412d91d125662f9237cc0d7254e2952350c82b2cae01a4012882b0a22523c1359694847f4f847d0823e8bc35b5c56e437b80d2531c35086f9096a45e4175842f09620ecc2f0837b0e0a23749558563110d23761ae8abf116a2b2c1cd86190422384c8ac470597762aec2b1859c86f70d745d088dd174a2ae45d7839b04da0dec382849c8bc345e403482eb076612c421784b5298e25144a485e10ac615744b081f112c62c54108839b1d81258e03491790962142406e80d7155e05d439e49618a12232c26a89248bc312d49d392ab1196178445f4949928a12d44a4856315fa23ec639826d03e254d24a4c945274e22ec47d859d8c3208442ce4945896a14244a2894912be) (q (ReplayFast.packedGroup 6 0x110c21e8069004a01541e392f72b7a06dc17383ed0ee9152e8658383085e0ddc2a543d980da0ee41bc852f07b210bc774854b80da01a40128511291e09ac13a85e30a435b1cb2443b980d201b403d8ee8851301a403d93470512102a086c069004a0c040368d05204e3ba207bcf1111cd03be0348025060201b468280ef02ee03dc2848df709fa019ca2584432776137c08680532bf60cbeb0f8f5f140a06ee197967319d5043603680f700d200941808d0509fa142427b852b28964eec2178df701de0dec02886eb1ec205d423f96732a860a640868afd15ba18641088d2b03b2065c34385210dce15442a5410d821a035c532873d0b39062e03480250a12512c9dd84df0956110c03384fd1bee0c046828f531e1611f4762954b2b260abc931832f1ebe02c400182291b4a062a07bc0f703760ee4578849f872e443a1dcc0f703760ee4205848f0d850ee63618397888610f403483c7021256f424791c9081106ee1cb8069004a0c040368d05077203bc0bb8a05080a10bc0dd440580d2102c2038d7908f657248e483b0877303dc22393b70ead0e5e07b80ef02ee01a4180806d0022444404e954520a24bdc60c83d918de2bc46358531085e3aba07bc0ef02ee01a4012830100da341407b83970772587c2028afd15ba56ac2b185a6880b01a4012830100da34141cb80ef02ee0ee4b0f8e3d00a203dc1368405085e102c24f846f08fe375c2ba8415076646f4779833a8aeb0dfca6893030d751056203840b00d20094133841d04ae49bc272902d283a0cea202c0ef072e10142ba81a329a1101607b849e877301b41bc839707b210bc1dc892c87b3102c9a38d78877303dc1cb80ef29a226040d18574872f4edc1bdcb65125906ee8c694d702ee06ea144c069004a4edcafd905104ce049c9f0800304ae0b6489195e704fa02d417d82288377035c8c640f786f203bc0bb8069060201b400891112a8a414404e8d79085e24b471e80c384da59b204ec069004a0044ab49051018613aca20825f26ce03dc20391bd1de6027207bc01109d6510412f84f11ea601a40129569087a0cc46d193ad05fa031477a9402818701a40088025060234147a990512222512c07b843d08fa4bec144954b055e57c412a825f05fa06ec06140ef80d2009403680ef0a1237dca2593bb09be3dcc1a8c4fd26ea06bc7a18e7d03b6173c290822505fa098c8ae40ef80da01a407783511ee60e0c1aec6c315e10d4601283011a0a409c00892f717dd03be03680ef1ee65ab41a7d37504ea5b22077c06900da03bc7b98233804a14449ba948f1cfa438413a946081df51bc03680ef1c7a01a4012837901ba2bd456785112196523c217826b04ea178cb5d40ef80d23d8c03dcf5326ea363417e85111cf901b6034807b00de068407793bb05362abc0368e4b298601a4afd806f257e08cc38285630dc2580c3ff423385d60ecc119870480db01ec03781a101de01a49dd829b155e137c221834f06a201b41ec435181462ff21a7c06f155e01a4afd92bf069e01b4b44434f85d6028c1d98233181d0a6e2848069056645dc0ba812f0cb501b62848069004a014cab482212d5a072c99d80ab04ea489c03693508467158c71141a180d2009402995692bf6102c203944b094e13c4a06922309320cec9e68fb91bad03be03d806f034201a4afd805301de05dc23c8aaf046607240db969700de01a4afd829b236a158c06e92b92aa10a6e14d85630a66580c6ca429b8c4a037495c8805164e0674b0183510ed2164c2c686e4846701ec03780692bf603bc0bb8479155e10bc0d094c704660d7414d8bc92aee2afa14dd34f0ac6037478888b4846701bc7258069298e08cc2b1853319f23c4406e8d73118645f4202423380d257ec38241b7865e207a077c07b00de01a4afd81a101de06c423c8ee881df01bc03495fb00a6531c04494b5155e06dc5cc8b9f2d5e03bc46d41b780de2ff403495fb00de0a74a6381b70ac611dc69d84e919f21b4c7888d3307320e5c3548d7311c2227c3c6878f07720d3c20285e5171e1b2c14d860a836f01a4afd969e80df01a401280532ad20f1c29e907f0d3e427ca06848324c60b9c9af806f07da08cc7bb41a1834201a4012807b2bf610541bd8177085e11e40db8aae88f30acc383910b05ba5a8a20ac1a102ee01a4012807b00a655a4afd94c7296a1054205840724463e2c19d93cd1f711056217807b034205dc0348053298e52d455795fb036f03745788afd2572158c23b8619254e3a4438641a180d201ecafd81a1078e1a7c084909f178211bc60992c505322fdc23c870c834301a403d95fb004a06840db837b8816101ca258dd71f1609fe278940c836f0684034807b2bf610bc0d88bf7159e4a9c06e826b24aa2d120d8c069004a0c0428882212d5a072c978923f2246090c99241a18342432c7b941a180f63dcc044c069004a0c0428896ad03964bc407b8275036204bc891407b8cfe105413f8069004a1424a25842f096a01ec1bd81b70112145437a879d0f362afc56585630c32068237ac26d2da906de25a81b700d20094284944b085e1bf494796030ac61bd45988e4702ea2ad237ac069004a1424a2593bb09be12ac13680d729da2a6c12d81750dea501412b46fd8dfa20142b192a70e7f3a446a6467f882a09fc28484b500f60decb548069004a) (ReplayFast.packedGroup 6 0x3c64318caf162632e499e8a7c80f703bc04e8069004a0c0468280ad00f603c4084c49f036e1012078c07b01e203bc0318069004a0c0468280ad250a348441796cf021101ee077806900c601ec942409d80d2009418080ef1a0a02b40318011204e551497b809d291a05640ddc1b516250566ab9839b1f0e2cbc59994f9156503be056806301e203bc0e48177037608fc03282bd08e2218c6578b131972056453e42bd80ca187c29b96db00ca580c14ac0d705135bac54c423f97a22b245168827267a2f5a11bd08f1a2a55920e4c0ef00d20724a42838308e1072607780f1015a018c94281bb03925a04ab983dd105d072603480ad00924e249db833e83773134529884515d6315c5d68159882e48d2084cb2f1192487459940f780ca4edc3b340f180c61d8a056c069004a042407b80ad00a657ec0d0956901e206c400d81c908f220ac26f842109564a24a9384ed24260984a6485570f2a42aa078c069015a57ec08480f1140902b607b810900c602b4133812704ae09ac16c80f104fa0a2c942936d081a1d8caaf92ed2db6200a078c26704ae049c16c8511047e178a056c0f700c603c494280ad15d62b2459286fb100502b607b8069015a006caa284bc815b018c08493f900d2012402e806301ee03c49428763004a12f48408159087a110caf384e5018234d4056820b05ba1c1c14c902d0812103411b926b0d0e035c67481ba846f3134529906d108906ee5298a8f2a124d52078c10900c601a401288dd03762abcb40876301ba2bac58988c901e228020ddc8dd0bd503de084806300d241f407b95fb034202260448479189503de83e80ef80c601a4a63823700db30340368aeb15922c9439588c880db55c4b6c80d7151e1cac516406380d20094180806d1a0a018c0bb828900a601bc88881a1087a110cb0f81bb060201a4012806d0512341403181772c3e01bc0d0842f2bf603bc50292bf01ee0b4c58740f780d20a24afd806f034201b40318177140a4afc217826d057a018c03482892bf601bc0d0806d02ee281495f842f01ed0a26031817701de01a4012830100da341414485091bee13f4a2584f7085e4eec0869673052a0144375847f025e1024aa1840d055a0e5c1a184f70a560b8c9d18dbc872f521c292951f05f90b8e27b852b0fe236f41a185c8852b05dc03480250a12512c9dd810d09fa0c0421784b51a0a062cab384f70a560a549d18cf90da61af468a82e32cf2036445942e3940627ac94a8898852b13dc29580d70e7a172406e86d306863b8c44d428987b2018c0778289276e127c14a82e30eba0ddc36e86d30daa358c68a86ff072e1fe458689f724ee2c421cbc26d08ae0e5c2178407081a4aac90c43979c860f4a171c29505120f6403680690602009468293b700c603bc29782e327461b746b18f1111721eaca8488c285c701a40128289276e14bc14a80f7085e102c8de846f1de60cec1d9837f01ae1af439e8cf881ef03bc0348025060201b4682806304da03dc06b873d1e210a5614483d900da01a40288301004a127c68293b700c605dc0778267024e420412b826b05b209f4145936d081a10749378d17082a10bc14a82e30ff24bb4586429580da01a41448051210200941808d0507b2049c031817704ce095c16c827d05164db420e926f1a2e105421793b7081a44c40c2932903da0a6413580ef0a5e0b8c14a81d70c8a5924ac292ed10090b8e06b964925da5b2a144c3d900c605dc0778069004a0c040368d0505120b8c202842f036e559c0bb8289072d0b8e1ec80ef00da018c0bb8289088e0b8c50780dd0ff22c344fb90c51621115e6568e4110c10b8e036806302ee0a240778069004a0c0468284570a5e01a401282d3085e102c203846f081a1314171855d118d0b4e169849d01b24714558449da38a27fa22bc069004a01b41ec80ef00c605dc1448457085e102c8de846f1de60cec1d9852f06fe037406b86bd0dae285a22bc26d2cda14dc06b87d914a2176452640f781ae03da144c28914090f66031817701de01a4012830100da34140338011013a551482892f7080a10bcab3839780d200941808d050a5e030c9d18f1105a7230c44c88c7110e105c7e2947a81ef22a470488ac80c703bc0348025060201b4682806300de44440d08443046603da0ddc50909fa4eec26f810d03763d7a07bd5fb053a587c0298a051fee3d7c60983b317fa13a469680f719f62d22119c44300d20c0488880251a0a144411096ad046640f499d8e4e80c703bc0348025060201b468280630a1237dc25a84fd00ce512c27b93bb0a56137c1a8810d1d8a1e941cb80510dd611fc60984092a86103414c82d3116e2b341cd83d885a701a4169839b01ae009451883d999ea346493583b9876622221cbc069004a1424a258df72776137c1a88ee885a7035c44f410d8842115a031c06900da04341198063093e2b441cb840b091e0b4a1cbc39705a5018e0368069004a043411983011a0a4edc077852f00c6304c1dc80d71e2222da1dccf11113d018e0348025060201b4682810d276e14bc7b08011046601440778267024e420412b913104d60b6414c818504fa4ca417d828b03da08a49b6841d24de345c0578415016e10bcb4d81d70d0e1a2c37f865300c61274473410d80d20094180806d1a0a04341dc83d90a96281420287a5036f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5640d094b1174d068602f8bd30ace062e10886dd1ac61cfc0c0415982b2062c02f8bbf0ace1b746b19509103a06844bd86f301b64ba20d0c5672cc5062ea588ba282b3056402f8eab0692062c8b88dbd082227b20c5c56701b628ba0acc159031652c4991418b83160d34a8486810d1211a4562418ba75e017c4148567220d05660ac94b11751056676a9253086a2b120a7c6372d2e2e6c0a78159157a035c5114159891e102c2178409081a0164a07939b02b2062c0d0897f24a62e9a0d0c1a124a62f0a0d0d36b12f1062e02c848f02eb102c2048115286e550c1c682a50992424482541599e120344247840b085e1024206936b1441034624784090816116402c841f286e03420a7ca27029b035c5604135a64e283a08ac3a3002e40c418d91a08213108c27f839d287103de28984f681e33db46de40d1aa220e32067c0631505030e82c83bb042a4bd43b740b399f21b5467e8ce91a2502b61cd8e8e8147036c53e403f80260d640108425007e0fb406882fb04923d4434c406f80260d6401080631f5e01bc19e4089a21a4a5a037c4c9089a1384037407b83e252da037c45f09ba033a036cc390a6a32ea034cba900ca3152033c52f1a71018e0348025289a01a401280630672019c1c0806d00a657ecab48583003201bcb5a8aaf00f602245e38cbd10c632e4600809d8a5a5902044c75d01ba4ae4078407b80ce018c19c838100da01a401280532ad2006403795fb0b060224297807b15b22b244018b332c822cba044c063067201a4012806d00a655a400c838100ce01bcb5a8aaf2bf6160c03d93a325722b5406c810c80f7018c19c8069004a01b4029956900320e040338bd900df06c4865406d80c60ce41c0806900da0064aa2807b0376018c19c838100da140c00c930d00f601bc1bb944104b6103420c8089161a51ec5884089803201a4aa281b480f7018c19c838100da006403495451896018c19c838100da01bc297850300324c34a20825b081a01a420c954500f6027406c808880df018c2818019261a01bc278841b28821064034956b06a652647c48fd30c761c7a04ecab128f62ab2044c9f114065a2c4f5407b80c60ce41c0806d0a060064986944104c642c420d80690832551403d94811dea3ba413680d70e7a037497f8a0880f7526421792c901863ba2037c069004a04d4a3f944a80db018c19c806f105e01bc034802500c634fc03d80f7087a50c41e18ebd00d901ee031809d00f6028c27580892b06498c15782a71a1a0bec11480ad090a11f405984e508363caa059c069004a0f0ca4c905b016902760318aaf00de01a40128d3f0a220d54afc8135290255ccb408ef50a5e5b3c5758a0116662cbc14f8fca80df019c0348063067201bc04e93b701ee160c3ae843d28620f0c1bb8ebd016603c655f955115a102ce06b8a49255628da04ec06f00c60ce4557809d250e028a04ec069004a018c19c85112196523c1aa8135085e09aca408ef5106901be0338069004a018c69f806f013a03c49db85830a5e03dc2178109274602ccb01814d157102ce3f780b30fe504363e9960313d9042613687f101ae518a07bc069080e526420d943081e302740378aaf014603be03294c2815b13c4204840b083e110c778409d80de01a401280631a7e02749db860c8147018c2c18114813b01bc774408989d6018c03480250cc6108c9f08eeb1e56579c221833105ce0fb418c407b80c601a401283552bf204d4ac1943129023bd47aa406f80d2009403185112196523c1aa95f9026a10bc221826b2902139423e852f0a41019e034802500c634fc19c86cf06b2107c20d943d24de536ca3f833a80c701a4012830100de14246fb944b08864eec26f807b00a657ec03380631a0a08cc27e832e80c701bc03480250a12512c9dd807b0536018a033c06f00ce01ec03494c70146014ca5a8063955e018c5e2407b80de12d4031882f00de022404e8069004a018c284944b00f60c0468293bb09be37dc27e933f06a20434762852b0ec60f940568a0116662324597855f0736105c8a140ad80d20094284944b2776035c4578a99153a3e1c1cd855f00a211fc67a84092a86103414c8d190772076204ec069004a1424a2593bb09be37dc1a893b703150226044806300f602745758ac92ac2200a04ec0632cb6018c0378089013a01ec05696d92db6067406b8a99153a157c2d340ad8a12135204ec06301ed0226031928500d20094031806f0a12512c9dd948f04ea053c0978c4a80f701a4012806f0a12512c9dd84b51bee018c0338361014612c4044817500f606ea044c4df2ce60454ac1812f055a070c686852705f6156a03dc06f00d20094284944b0962538c03194c700ce4eec26f84ab05d60ecc27c81751e3210842c48aaf08de096c1bf84a10d7234f406e8ac9279e2322037c06300f602740bb806f2c3e312a037c06900f602740bb8089004a014cab4806f034257ec0568063002a11e45578763047e03c406e861e813b022403d806f034202b4031809d04664a1204ec1a100d257ec0d88b9d053a304c5208bf51812481c608408980d2009403d80532ad201bc0d095fb00c60044044407b815a018c0348025060203bc682809d00f61d8c0ac9485021105661f280f118964edcab9839b02b2035c5928803165e08dc5994159951e1fa454c82371539) (ReplayFast.packedGroup 6 0x65606d80df1405002637d8653001102f605e800f0079064e0ca81930416065cb2f46ff81c22d6a37ed45d17211bd67ec86d48dd71bd406f86ea8df7142c7668653219d1bd64fa80db16011bae06b8a688dcb330c2b18cc48dc321bc2b1886c8daf196c9fe46cf8cfe1b2e06b8a868d8710e4664469d999219fe2b18cca8cb7037c06d89fc8ca709d413787b68c87142c767463b8aca56d231bd1d50a45188e48a8563122d188606f92b68c3f44c417e442589fe1092306d2292a99182e06f94c48bef540452b42d389f20b4a2f5ca6d0bcb035c58245478a5a14c45764425884a0c621b3c4e10b820d9c675454586920d2c42e45418a5a14c45ae40478a8a1dc43b98541008d151610580470a8e15143c345e3824a36a408f414f80c6053c1ec45c99a5a3982226c0270a220d5c9c78ea11d76113426489ef1f090e16159825724aa442c13b83848b3b009c28890550a7a07ac88a909d04324a340548db90552545a2c9c567086e1672256c01f2a5d0e1613294c9221a07dc99243158532152a174c4ad275e0d6429c80210a2251147ee90350992164c1c294511e720c547c082e91efd11c602b806308e1164e1808d568627014c012853d078e401c861920f0936573c6eb831325ed163e00b93dd22420f522c6c5631cad160e2af8e568aff118c2d645758abe06ea2abd2550979152e2968e268a430884a06925522ee4c9427882750c42072a26ac057056645dc88593e2899b158cb3b44c5958a035c51544718a7a11c225aceb9015512c623b8e5689430e7c268446988d2042629e8108893f005c986841b06a6102c24383a9093b0e9c9e24353888a0d4c74e4479802e37ba234c32309fe11a2238c48f0d3a446c8d84469884644ec77595dd2022120c228845d2359117e135925488af452434f911b24950af60c085af057a19f2223c49b0d3d110e21c826d23ae391221ec4392aed10ae680913522291056283852287a714f402d82f105f208bc82f432f898647e424b407980f25aa20ddc34b284903fe9de923c80f3053439683d300f2053407f832f03763c0c1cbc3551df6494a197c3b50a62105410a8a21065e55bc13c8259053238e476380f3072d0cbe510832f0b2e5a02197c215076a14c45658bdb2a3610e43588d1f0cae33f435e839b1f7e237c1978aae882b25e44a384152ade4bf43de4415930e26142b1964e8223044408793b888233bec1aa43d380f2053407f83d308220c1468493b7155e3cb49db8aaf076a0374b1188b5081a0e6c68c4411860a34242088415087a035c781842b113910f655b88b508570d541cd846f293910562088f33172910461828d091442070c20880d7145a53bc44e4411876a2b2c45a8ac90736114c72886bb15861b9c87d905c87a728841cb80d725fa1f521cbd2fd0fdd0cc630c856308ee0cc203cc0790c6d093621c8b5480f30e5c0a68079049a104429c848d20c210bc1e991a4882301e40a68397049a46942c78215077a15fc2988a9f053e3b1c06c90d6849b14c402c8d9b17e2123c9db840908161034217824d130e10f42b18dcf0abe26141a18349130625fc2de92ad25c60e321e9ce390532561c12c424d9c720a64a38825880f30e5c0a680ff00f25a5a0e1c023299d01e602a83050646366c5f8848f0812102c2068459085e01e4684948b2a860f64a1e82a5055a55bc09a83d30386373c8e48343049a148a03cc48f081610bc2048459081a521402a85310646104420a807908564fc421e855f1b9e0d2c41083d3104910f636986d51a2a1abc21ac30f065a0e541d9838c885746244134079891e102c217840908b20154191858b046e4d941ec833f071a01e41ca86c71b96205a20ad1890fdd10468c48828880b3d941c643d9891e1024205845908a2132497543d3891e2fc46cd8055210216f4a8884e5071a0fa497143c3859204721dcc42f2ab10e5e07f8a2087274fc48b64383a99209521c0cdd924790dde00180012922574405a435386c651f207fc0ff2d510d4622295d6837725d4705898681ff5a5c0a681bb01fe588cb10837708de102c217835306a2014402582990e5d0dde7818355876a463c35d8ce927d23a446714353ac460c8c217840306a20a6412b910b2a86048c095826886a33ab43588cfd24d60844781433f88061144266811e81ff05349db81bb2c4203fc8d482070a1e09e419f40ffad0206ec0a69621276e0ed429880ff0c850cfeb1b833b852209a20ddc1bb0c6d030e67e86bd01850ce621c826d1a350cc614f86be865f012c061431b88e64ee214dc50705350c261de821516a90b8e32b8d5d0d621aec39b42d989fe13841b382d38b8e33aa15ec6171c3d0a9e247913a837706ec0a6c14d27ad0a7628384fb00260dac6ba871525c61704215414d81b6053214dc259047f16f4a3c42378ac610e42ce4233877a54320e4c3bd1bf906ee191814f2d2d06de1de8f7483630ef4893417599c217dc311839322360f5208ac04f0229053e02c848f01a205d209ac1b1029e14ac2988ba5281a04d20d8c1b1029d06d62049057081506c60d085310a5a2e4ca1d8b9e8343017c0d881b5296214b40d08bcc836b14ac02f8b430a5a15fa0d8c52d0a622eba078c34901e1056627486890d520c22078c0f11d3d053e0a7815901b628920acc159167a053a0d0c05f01c22d020accb9b029e)) (q (ReplayFast.packedGroup 6 0xff61af87690147028c1db83fc86bf221c61d4273a59209cc2b2843309d21a248e0832c84e70d7c139444d842a38cc04b80990a9e1c5c25f82d70897199c09f435f8aca10cc4184273a59215942198edf09d21a2439041698ece45ec05c806f02d215942198e21032906de2748689036d05a692780df01c215942198831154502e60378323017209e40f090ff04e6096486a82ab2cd502e603780b906be05a48c280df110e2c4a0b4c06f01720d7c225850b02d2036c44f444b80de02e41af850b02d2037c95c8565282213a4344883486bf142c27d901086b7037c3dd40b980de0d6c5db835f01721f3c4f489db13920ad62b391ae817302e42b38401197902e605c80170f1a038406f8aaf2a523d3458940b9856a038406f8aaf0566015c46480b9164a0d340d280310c9a19c436a881f1ce50d7e037835f22de113422587d10dd21f12226c86113850d7e06f856508664ae4710941116290d6e037943b01be036c50094c10866159454b8e2127ce1ee41a6893a83c309e428793a503c10ad64318f4710fd01be037919884a7037c4a641698a7634940b4418381ba2db20aec0db116101ee17f801f002636dcaca406f8dd6009ca67825300de057403d818318fa31a463d90791835060e0c1856501be2b7457e926d15e101ee6908027056a01ec6538c45199a2c7410a80dd155e49b4a538e3f0c8a4e1c48a407b856a01ec5718b0b24fe49b458f407b856a009c03d8ccb20f253da03dd291186601ec06e89031c7e2aba188c20b05d307b4992418398e23d1c647415d84a601bc1748cc91632072c6658563243e1b4c0cb8d3d01ba057c0ae8aaf04b607b46dc818326490ba6129806f056b037c5968f47161d094e037825318ee01bcad48253804e5704a798253056a2f2c664867f296d0ad601395c129e6037c95b87f1296d094e0a98c410b3a362a0a9cbc127e901be0a9806f04a61baca79844c80df054c0378253ab5231da116d40b097901be375822d00de13fca2282531632074401380dd155e369c71f825b0569094e0e892c929e6009c06f80e1155e369c71f825b0fe236ec2b28b2a80df08b40e8851129e6009c1298b1901ba2abc6d38e3f04b601bc15ac8890ce61cda129c1d12592037c12980e1155e38fca7288c484a715842b28b2e845b14441168d250a76194a116d4f302d23104a798169143a1444a7981692592009c0708aaf1b6a38fc135806f01be2bac57486a70fe505a615a853b1ed24e920a9c539249e054c9c78b5f0a160c0c29c938f28763b34927802726b645543c5835b0dc606cca568f830a4e0d7c240872f117231ec4448c79296d054e1298153287622dc46185392a160c449d8851127e632743fe8c9482a7094c0b4853902a6317c2828dbe82a750ec45b88b5287614e49278511004e054c9ad915505d2363411690af053239a40cb94ad0416076467e8f1519f215843a448b7a49e44aa21bced118b9094e21b8253116e230e927921b1173493c55248b78a72493c0bb950b06224ec428893f3116e1ff46ed48b794e203645b94253886e05a429c82530a0a36fc630425384a622d69278ddb0dff493c0708aa684a7074429c924f0a22009c0a9935b22aa0ba46c6822d215e0a647348197034a52b41058cf304a603743fd8561100110de927843728761bfc397d45f169d1bfea1d924f2a1614449df443782d214e421b85051b7e50ec60b4437a49e50ec9df8539249e14449ad915505d209ac21b86ff188910de39786a71c1220f421b87f28e5f2ba406e8b5882d314c4927943b02d21cba355c6ab2aa912c62588942827704ec5784721987606dc619465d8e42197244fc943126e1ba44a040c38cae030a44ec551225118a63148c6c8997107c246906109963a5a233c3790a6e119a444cbcb18810ff620083fc910f1004297886d876e0ff2430c9dd0dd2273242ec5bd0b0253849ab4835836e2c4a417d2c3105d20c61de8e1b2225127e27d849e905f3764412482b922202e44344829842a0ef471c832d021e35f2413c52b037511a6a158468904b0ef491e43d189e20f42410c865069631ca40fc52b1cb5207643b834b190520663e287bb2a2a1f3a23cc2ff08f1205e21f94e68b1f4acc8ff9274898713fc2118d5087cf123c6cd910f1dda570c88443cf8a7a013c00b83a327ba570426191471fca0f3cae583e72055130e29e83a327ba451c261858e8ffb1594a5b46a7834a1a9a339cf2f0ce51bee2af86fa8fe307c446247ef80aa1fba1dcc40b077210223f7c48f2102543c9f8951122da0e323ded4850dad174603191030751116e27f842322763bac1c3928906324d5c165845b05ee1744a2c479f870e5784a7e40cf81ae033a3cec5510a451e6e05f92248f2b569c58b478f8a5e32923c6c52f19691e1e297885e8ad715ac8d747738a6e32d23b8cc351cba20ea3b4c53725951d9e06f8b2a8eaf493caca474ba15210061ff84011a451cfe0f889188e6f05840f8890f25661ec2397c53116ad1cb62b28c8e832759340c9472b8ac61c1238fd5af01be2bc43748afa8e2b20e48478c2a8e0b14d4a7245218a6237220e5c52f0a5a32a20b1c0530442008c29081cb09e2142c6f881e720be0aac25c824505fa09bc83381630319072e29080530442008c72981cb248609d43a593488df709748204331876a0cc2329d3f51b8d) (ReplayFast.packedGroup 6 0x3a6013806301ae29b2067c0dd16dd030e26d95988173018c58240a98aee09a2037d3210675009e32d802712a6465c013c0b90152196c013806f019e09e4585945d155e46a492a956f01f62b8c3fd80c30d622092067c65b0172033c58e40b9804e196c05480e9019e048406e8aaf03961b2c13c92550a1e58dc19181472ade06241af8c470172157c0c141218396329c13c835f0aae30ca074c0cf0cb6037455794771991033e32d8b190152196c013951b0d12033c0e58ffb1cfd033e32d80a9004e546c35886bd0cae1ab469e80dd155e0c8c2c5844f087208c41168da7056e096c0b080d714ea0edc297837f0f0211bc52581d3013204e4074812502421d040258137269502a632d8b190cb6325c32d80ce80f736e4aca402780f6273c03d80271631028e2af8b1a804f01ec0378027014602a429883bd042a1b2c13c82728153028c12980a902d2143c13c862b235255bcb1b8c4704b620f42db882f0dbe157c61f81838b7a310a0b4d4b1188902a61298a390c5653d2051c0a32b42133c21c83091cfd028e12980a32a361ab43448d3d1f76311c0f5853d0151028ea8d868901ba3eec5c0402780f60e040518c97004e533c36540a382d214c464b82151cfe009c28885630146064a0b4c1b30aba060c6148c9b03d614f429686dd0cee03745b680a98152340488a848b043246fc0f682a902d1060e28881830b3a53da0d9c58b063613c429584ed0a7a311c93d8c291886487c30c86d90da6009c0cb870f1a7a3e94a47815f04ea09bc12d87b70366179a18dc3fd0636060a1fec3fd281a30a21fec59d1881060e0c1802701ba2d4c90a8b80870301ec92795a0863714440c14253a876493ca7a41b78f9e12b444a4153aade280203dc06f02a601ec12981d1036e457c18d850f04f258dc13c85b704aa096cab7840f01be16dc3dd89590dbe16f44aa431b82a601bc03d8253036e037c4ad817503a2457c36a86af086639d4313968f0f7657344aa41b7863609e412c8299036d0c6e1de8531036e037c070845524fe085429883bd222620c437a86590862025c04c871705aa112a129d17b00f6054c03782530c5655bc1de80df15da1fcc2b3852d0701094e0a9807b01be038406d825324f60c6c2198a52863738845764253877a0c6c5c88252863714f4680820b14023fb4501425384a610cc50c42539c422ad20b4c2fd02c209bc12d8db8815314f46808ff901521a7a03dc153249e05a413c8259053201ec49581b79c720ffc8bf416982a605a403d924f0a62037c0708ab30aca06da0a9c153299e009c769827904b20a6412a94cf004e001c28782532c6e0a4418d80df15be2c2410a85671c390c6e0f5853d0b35094ea6780270dfd054e8bd860b01be56cc01385110eae037c0a9948f04d608543778b2d014710bc8ee8fec80f7037ca1d924f105901be03d8af300f6094c03780a300f609e4552947724aa096414c95c501be2bf418d8adc80df01bc03d80a30e3e0ff431480df15e2504457d43fda8162a92051c07b18ee01ec129806f00f6028c45c862b0ca612041fe46538902309456e83bd0ace48ba315c2790a1e016c0f5853d2c6e095412c82910b37558c82791fa814701bc03d80a301b6299453183bd01c210cc5aa8a0b0612082c52282b31fc115be2b3872c890314c42968c248147493c552807b80de01ec24080a28a37146c2cd4481939e55bc240801f05fe0c8c2b78231163232941db8323089e03745578e4d1112080c361876c8adf007c0098dd31b15120600f82ff002636dc6c543cf885e18aa126c86f0abe21aa0c4c2791dbe10bc07a80ed01e618ac0818734817320f46198c3f076e3e7c52540a380f601bc05180b9031209321afc215077a09ce12c829904e50ad62af81e0849b09344e74189a3ca2c640c4947709790626191823129ee0c8c22783bd01ba08546648e45155e10e43588db50eee195c0c480971c7e20aa05cc07b139e01bc03d80a30172093658c824d04f2096414c92c3077a310410a82739c7203cc763424d877a310410a8ccb049a33220f0c215077a1b742b788308173493c6c540a380f601bc19180a30f1e02e44e0827303c227544e98ffb0d1254544a94273a816458a05cc3230172078458c86cf0f1e332427486892a35078613c81e12cde09ca05cd40b1b15028e03d806f064614f4a1d83cf017209cc051916284e743fc0f040b98a7a016c15991151a0244d48fb82a9059a36e49848e78814714f49c792790dfa13a434480a3163e2c5c58e87fb077a3ed2051c0dd2a362dfa03dc0b900de01ec8cc956f04e6028c31092c909d21a2406f886d1069028e96482b50aca028a15ad2c9003e1b74274867701c21a245578da71c7e096c0b080df0fe220d4a08835e84e7004c00f8dd32b2901ee03d80b882eb159c2b289e882d3493c49540b9817201bc0b4817504e60ad487f84810a7d0ad624080df12a225543dd82b512b916ce4e190370f891206a3b892a84e705d4964827927ea09cc06f84810ace100458a4481842a46e2139d4772b2905d68bd82730a1e4fd40ba84fb25060ff613c83fc82eb09cc13c832302ea0ff606f82152372159c596417584f2143c17f85392a1616cc003825502ea0962139c27905fe0c8c29590bf276243fca92825504b233c4003817482d302e4037816904e60ff48cd874b1391))) (q (q (ReplayFast.packedGroup 6 0x256c4ae9255022218642b1826b1f5107ae0138063013204dc0d993b7036e07ac0f789e122de018c21c822d1ff6158c34481bb1d3e391440c914d2c9a471a116c9cb134a3acc159925507ae139c13a9371265a225a0f7c027013206cc9db8063137a26644df92552ca204420f5d16f134e26a44d989b51ff60ed43448e45129906de0318b43091e14ac2058409085e10341ec936500ba12b46ee8395135e0c3c35286a90d5e07ac195834b0fa23fec0db41eb937a3eec4df41d3937a158c4df41b38132459a0c9c9c90ac6272a0a7d0030f75051e031894e826f02644ab8099029e009c0d981370326051c1eb96771389064e55790fd07ae035c25889368307018c4dc414f804e060c0318115029d060e04c916482a732e42af8cbc828f018c840947522763bac2438451027f138477983af084904f606b8a788273364c14a41078a6e2c3a07dc4db076103ce06e85408187101c86d85b0813303ec01380c3276e03cc09b813d0a6204140838099085e102c237821502724ee4b3b94530bbe164459941399626535458a4099842a0ef47198e3926fa0a6435882570cae33f4380825b012e02643c1854f07be08e425f82d7027e07c422686691cba191a083c063028d03ee01380c3276e03cc09b80fb020e09e492a80a915c1041e0798137004e030c9db80fb2572041c217840b08de04445768ae10b1a2baa088c40b090e101c25382b324aa45dc02b811104ea39e4a64813902390446159925522ee015c8858e79078609a2083d37d0d121abc0e986d50306072a07dcb43091e14f4205842f03124df434481d2818704dc01380c304f2086412c842f053238e401380c3043210bc13c82592352096c287820701e604dc07d96370522064c16d9563057103eea52875e8187009c07981370186074407d8aaf02223484083411181f62abc061802701e60442090c55d284504466c68ef70a62044458740fb8186009c079813701f604840f583bd105210bc203840d1b9a0d2c731823302a5048609081eb9566535455a4121905210bc0908afd04662bea090c53100c6045477587f10f0633f4b5c8cf881f73634246853920c23bdc09086028187009c09b80f30286030c0318231155e03ec95c8107820e03640f0ca030ac628020e5c7ed1625041ea11875881f70ef4083875e818703cc01380fb085e102c23780c30ebe427c14c8e631c561d9207dc027026e03cc06180fb01864df435686891a2a072c0e9caeb1f762bb20e5c3bd0396398c7dd8ab302a7200c06c815283974e6c2418063233a074c7c940fb81e604dc013937d0d621a246b980fb039630947dd8c2283974e6c84f8afb15fa11bc18a40fb804e03ec27481cb15d611a4b6141cb89d23eec5768469274503ee2968b2c81e704dc01380fb01e604f613c821904b204862178f8c81e703ec0e88137004e04840e584bd276e348409e8027085e102c23f848708de101c206813708724edc1de835f03c2373413a826f083a1edc1a4834b287a13940798caf019a218a09ec1d11a42041409e41cb824203ec0e88137004e12f49db8d21039610bc205846f08720ef410a81eb18e2323c9dc918f28a61af42ef8cf883d710bc77581e188720784079c0f30ca9078665e82b51971072e07d81d10242009c25e93b71a42041409b813d877a08549be8e331c721ac414c865719fa1c0412b8099012e1e0c2a7825b027a07bc0f881cb0542177c41841cb87be08e434b86950cc214a405d8e5d0aa5048607d8137004e018c0a3812108723e1a090c121077a08549be85311c7203740f086b101ae1c042a785df1435051e02c848f0816422c21793cd1f1a0492090cd8d091a14e480b40fb826e009c0a391a9040e143c13c956f04b603ec0e58219085e07ac18380dd155e4edc92a81212c6e3484237829104d216f472a877083d7051c0e581eb0979086613c86b504b107ae01391a90a1e09e49db963705224954a678207026e07ac054d1a90a1e09e49db96370522081c054962283d7306499082688397009c0a3827904b246a407d825b040e04dc817862b03124ddc15c932f05b610bc0c9d1fb032e057c33886af26f906268d480fb205e143c031848f20364fc4090904b022a1cc20a3c137004e06240e584bd276e07ac0a38c3b1a420ef4a1184e7089223bc8018844828f0acc92a917700ae442c13a901b028e45dc12d925504ea060c1598cbd077a3884196855f0d5a064c65c41eb83d630ec6118d2118b654dc806967683d70acc92a917700ae442c13a901b03d6051e217840b090e39e40a3811c83d7060c9fc41cb831204dc013806303962d0c02c848f0a7a102c2049365085e10341c683bd072a50dc3518c2283a70e54206907f080e47641ea41cb9f0e062609b80270872062434284bd030610e429785190d123fec3994183a4aa503429581831ca9062609b802703121a140e541939a7a4dc40b0821905d1062609b8439004e030c0c98b430a7a062462a41cb897a10e41de8cb7186e391492a86b304d64a920d9c685004d064e21c8a330313158c71040c380c6123480f94430a72418466a908b26ca116426b80c2830711bc205904d1ff105a60318aee828f0b2417e8139a65a1cc2088c1110776085432a8ec708de0a6420482570bfe15f497d4137804e03a405c41218816102422c901b235209e4b1b85770859) (ReplayFast.packedGroup 6 0x1164228827704b20a640eb86870d5e17ac1d3c32b065a45341a48e8b0f820eec42542a1802a510412f826320a2018c17e81ff02e209241bf8409080e1304264849922660a821bfd1c906fe3644a7f8daa86ff35e48539201054340640424293802a4144281930d1cf6510420d826304be0dfc1508293077e0abc12c82e50c2a39ec2428ef506d258fa150c0150a06510412f8263261a106c82894dd093a0abc3088ef52a9617f2149c37f002a140ca20825f04c64c3420d90510c224edc853829308aa3bd42fe954b055e0bf40ff85ee85270dfc0bb801500c6140ca20825b261a103482882a105ea44041578f4104b21e8413582e503da473429593850c4e17d475b82930a36068c4ec42a186fe00549db90510a065104131861100c6097c12d930d0836103473d81d105fa07fc3d081971fea0e9c77a85fd0542552c9f88299259214a42fa8627936e26eca3d89bc8beb17d44ec87cd08ca271a2fac5a70a37157470a437f86fe3a6c28180152882098c12f837f077e0c1468485e503a2348498690510bea189c32d86d51eae27644f38ce913ca2564a518d0f04da10e428d465b83a23484281944104b64c3420690510c4e3d5c4eb947b13c10dfe0e880150a06510412f8263261a106c73d817706fe01f432d82fd03fe1e840cb865905723fd412c8395074e09ac150817f26721a0433e846f1a5a33f431c8a0f233e4d0a32dc17703a20dfc03e85e51a42140c00a944105ea3d043d081770cb207b4986841b00c60c14014806b063a0d0c1ba84db1f16102c148842f04ee0cac12c8ec90d61196603184c9805236c203ec0150a06510412f8263261a106c73d804900fa0bf40ff80bf0f424894318823d0542575c9e684c9016101f600a85032882098c986841b00c60c1417a8f410f4201f48538455054214fc27b851305a309dc22280c280fb0b740248503002a4c3420d9259055a1954038807d05a20a8405883e30639195616e82ad090e36ca329c957072e2c3a323c0d71659180e43e856310f50dfe00a905103a20dfc301860b8c160a22315c55d0abe21fa313c3d7072e054a305c0d72d71180e00a850303a2348405945f584ee030c2228ea3074e51f21dfc2fd03fe0efa2f2c06314da018c2f245e7855a09622e8c0630bed03f600881c11dca375201ec011038237549679085007a37fc14780fc8b9307046ea92cf06d635d47588f3f2975010600881c11baa0dac8428dff008116d64478fe711a1132e20c84cb203d16ce00c84188b3b000c817459b891e0ee229cc53909d114ce1a485328b2b26d42af89b08b2330c42af8c2e8b1f508c4d0458d984a157c610458b9b9e0d2c40e855f10e50b0617c82c124a1134e29f84d28afb508c4cb45579db23b6c83f403d82e242146ff803c8aa72b84a11894a8a9f38f4a818c188a8313a435486d50d5e06ec9b1883e8a73209c80944d3860a57fa25bc1f502e208f40f14287896e07ec026912f09da13f40b6901d03ce095414394b309a514ce1a5883e8913358c63584891c8234244254529841e41aa288c98b12990a4e3e6855d0f9d03a61a480e90526165473a44818d5234b4258410780c6120412a826b02b6498492f80e912da52cc99984cf0ee64e6408340e981d23902267cae1273230ea258c39b1e1e4ea2255c9051385129e2da86891a5a59a224fc3b51831123624681bb2cee20ea246d6771831122e2978edc891330649c989a8856307fc0b8408985620222240d2f31859119e4cd8c35260a20ea22ac049074e505a229c503076a16d43448d2d06524e7c22942ed82fe05f4135820b05d9113e14f80dd1611113661e855f1871112e480855f11fd10ce1359636886332b42af8cb081eb03d49e4442b8a7a10aa212d2dd1559103e0ce90f88147028c58f43ff8ace158466b41e980ae3404159820b03d207b47e341b38a0e06ca1fecd271a120dd21e1d3a70f550ea64dc8d0911f90e76489855f122d0e064e8855f13a90dfe29f90fe86cf14247ff435f88e6599a19dc95504da276a18dcb032a121fda18ac50706cd0c4e031831285a7138416943098a5e57a2174c0170ba10b6e031849e85af018c4fa42b589e217d2154c52f1c590a8603183a882a71d740a940c38186095214acd7f14f10a2639e8288822b018c08a429180c6422a139c0151bdd01b6233806c84a74dd4b644239874640c2116c06326c908667ea8026817b007405e420789be12aa0f7c063210d07ae1f68d02836f41ec01341b38a5e58b20c4c04d0911053e2e48722828f13fc9e14137860a13fc211913b09ee0e74aee91ad29b23baa088d3f1209503a66b186aa815314cca1140999f9210e476b406f88723952013c4c5004e03a413c8259299e46a412d956f0a1e081c04c806303664edca3c829100de09a42de80a90222253a054c027013203a4ab78219085e09e40d993b72352143c103825928f20a4413485bd0b6e062405485b28223269c3e189b70b1e24d2074c02703664edc09b8099022203a40db814703d625441ee92fd029e220a0f5c1eb028d03a60888027013204dc0d993b7036e03a40f581ef13920f7497e889520061f3a0f7c43922de07bc0c9856309ce225c97e90030fa107be88986d30dba06ec75986891a7a191440c8e712006222a0f5c9a9136613344da41118132009c0d981eb026e4edc0db916f1296)) (q (ReplayFast.packedGroup 6 0x10fc21792bd012a4ccc9b3830501a63424015805d00c6073403b81ff000e098c86a816d04d6065c9c88df502d70d24255400783fe0054a5983bf05fa059c0649429000e489203bcd79085e073413b816b04b213ac14c8076839b4e4c1cb96630d6e462c2184077839a075c0f68d5b032e4e4403b41d78cb637220e6c943127624fc8f8893681d30c1433f4095a6664d9c18280d31a120a4c00a806301d202547a99101296618441df82fd03fe059c0648045010a04ee7798370812b41440e8862926664d9c6bc842f012a26bc718966304c60ae409d8259072e09ac227413b8afe31ca04ac1d100c605dc13b8e170f66076467986870b2a1abc6ae8529032e0252074c1d1052618a49999367060a034c684801520a2018c0e08dd503da07fc88082771af2385c21781d70d0e33f43578d5d01d202565af820f06560d0c02280b7072e025409d8a0e81d3165467c40d381a64edc28d80d31ea607341678063002a41442ec80e925e619945368063052a598c06c8b70852b26dc3e189bb218a26f2074c5d901a63d4c0e682cf002a414428d81d10cca03a429b8341052903a634280e927260e5c3558a7681d346cc49d89410f7203a4a1246858d0a0e5c1a04685a366509406c896e8ccb17640698f53039a00540e881770542547c12f870704aa05b414c826b03da4b2467b81d68bb3018c2ec8b6f0bef018c89b45d981a63d4c0e69333054212f43294545872e4344b31451b8526018c2fb8293002a41440698f53039a0b3c0e886290c2205dc28d87070b52151414c847d090a185427083ab0bb20124150808704be07b412a81d704d633da2ecc1d102ee1ecc67980d92045146e0e882930c52034c7a981cd059e05dc99982a10f661764135851b085e102c1ae846f06a91766031825901860a6421781d91c6e0e9a167c01509fa510412f82ce839b034c00a90510526440415782590b52121423e861509c2575477982e504d6095c17a82f300c605dcacb8f5b09e233ac0e6817103da19945af8b6f01b229bc5388a6b0bb21f72332c2af04b2095c1728f5b220216a4242861509c23bccacb84f108fa575467586651d6e13d450a80dd13f6280407487d28ccb0abc12c91010b52121430a84e11de6565c12b82e51eb613c423e95d519d614ac135854501b22024811866516c5151652e87db13e63ff453140d3802a034c27e944104c6097c16780d3060a151433fd5ff03a214fa339d67b01ba27fc2af8a028cd3157c57e46678fd6157c3f3465b81ae0364b1c4627900a157c4004611a2664cc22a2c015052641440bb85450cb217d22a2c015052641442a285f58b52018ca658d788a8b012416e81d124b20ab432a825904d60b8469085448b5310248e582908a8b005482882930c2a034c305831a88eb15743a8431b89c213f400a80631c32065c0b88071079a02c2069c30500c60a4c00a905101a6341418d84eb08ea17d41f0846f08fe184499981ff0bde09ac05f83951b0a0fb42708d91237a04ac1bf85a9041615140c086811a5a18e464940bfa80236ac09580bf05f917be12c90d5023256722a2c5f50c224ccc0ff829301a60c6c275847507c211fc243846f257a012400a905120ea09ac2f7842d080e10bc21f84e50182020c6c8839502560dfc105868303021a046968639104215142bfc55f18dd10b6914857f085917be0ff801520a21b5470c8ce9032e06040b6820b04c60bf405f837f0bdd184614980d3063613ac23a85f507c211fc24392bd002a0c14682905102ee1c1c14c81190c2a1384308461580c64d82308cd85280207b43058dc88beb0a4c069831b09d611d495e801520a20ab412c826b04ee1226305871288eb012400a905100c635e40b583e129961304999849903fe406492443e1802a0c1468290510812480c8e5901909660a4423a940082d735e403182f307c2532c13b843f02d50f861798409239611642fa82908637034c149801520a25104131825f063612240ff82fd02e202fc2f7823d06ff04b4024808306fe0eac20483e1022e02c2244c31b002a510412f80d30092018c149905102ee0bd416e9259055a073412c812502e209ac13b82e108de01c495e80b10766122430584e91a5a463c648866510ad12260e883050c1613a436e86891a5a0ca48c785450911132629f80f686370054a20825f04c6034c031829320a205dc6bc842f05420bd40e6817103da4af42648409299609dc12c829903ae1a1c67e86af19d233e418d832b065a18442af83b5104118462fe83b50a89132695e8d79085e018c8e58f8b052209dc12c82990bd6075c67e8cf90d0e1abc19584c90abe17f470585448bfb3c8457c44c9903a06d474588548543012400a81ff0f360bf2069c293002a05dc15084c90cb200548288d7905e613ac03180d30812130424c94cb09ba17d613b816b8ba658da069c2f505e2005482891c923963e2c069829106fe09dc0b58254889f018cb319383089e2dd2264c063002a05dc26481d1002a05dc2fa825705720bdc16045f5852600548288d79085e018c0e882630572096413585eb0a37018c1d38d650d6d0a8600a944100c60a4c8288177257a0a8417a86591e8235e40b8842f03da146c20484c109321374228827704b20a640eb868719fa1abc6748cf9074e0c6e5ba80dd0635146e0bb86591af210bc95e80632396) (q (ReplayFast.packedGroup 6 0x140ca20825f04c60f9c037807d29ba127432a82e880df012c00a9529056644648469255242212dc17082fc800f00548288075276e001c18280811a1201dc2d4846f091e121c30a8ef326a601c49a2806300de3484616858f020d020603a8007002a414403180810b52123c2438d210c2a4d146168177002a01d46d880630052001c04a84fd010e098ca2040958daa19342a08a45106e2b749338c1c810f01d402582cf05ba4964156825904d60b8418d4081800e0054828817700ea36c403180292666011c0ff83e1017e123c23f85ef072a0eac13584e1018246f46c8842f02560dfc167820b0102060434086890d52025438a4075802a01d4281944104c6097c30880e903f6013467f84791ade00d412482fd1d020aac111921080eb00540bb8075009e03a4143909f03f64cd48fb825f055644342e6822e80eb0054828807501d20a1c0fd804d04c61bdc91286111af217d40658087087e11148f54107986a133c61c406f982e308c60c862915ba01bc4cb40f3949229545288711126101d603a80e903f647d2074c00701a71d7c06b80dd14110256187830b081a3bf41a58ead107501d603a801520a217d2041cd2100c6305c60c858d0af901d60038095060a01d40bb80631ea64ccc88082a1005209cc041842f080e103439789a101a6291c41c8adf20da30aa069c533077a3732041d2c900c602044d08083148e035c56f408380c60e9c29986b70772358c2378e5508cd020660b8a45183a20dcafe8adc80eb4ccc0318007002a41440bb8d79085e01d412c825704ee098c15080292ad20134690808080eb4ccc04a801520a235e421f85d302ee020c14382ab054607ec0268251054218449128087056a01d2041c01520a2001c690808300c612346164095860a001c00a905109fa57fca208263059e440413b825905560252040c0630bc2268406984e901021a244038e7516a1034e031844d0b220edc2248840812b018c2f080830102201c4138b50810758c4040c0dd0ebd001e00a9051000e378c02780e90102123c6cd920328820e94096825f280249640ff4081800e0054a2181d120a20c1404a8d09010203cc083825904d6020c0699662820f00548288007288603a404a813b03a202040838de281e707440798546820f16a408c8299060a342402e80630a62041c0f69401072a059c069966301060cec0ac83a882cf07440bb87b303b233cc34396b907ae4e043a84081809e0054999808104b2095c13b826303fe2cec17e4081a66604ec074804f28860054828816b010207fc83782b88103013c17881670c2250e41cf808082d74ccc09d80e9009e00546f1944320a2032c01a943902ce07fc15c826302d9059e13b82df018641d4914903282770c1468480e9009e0054828806309fa4b3c0e08dd504be07f49b381670b52120c30a84e11de6011479f920909e204ea0b3d2cf04c60b3c3088dd503fa070427e83051a1203a402780151bc6414428395ff04ee582c2e091bd088a45b404080cb280e04ee2ad852281d3005428180e8812b05dc0e88007012a00548289443027609641358531091104eea2182990a62034c67241078a62372429881d7051103a611c930c81a7196c1444095802a378ca21905100c64ccc04a80d301d2095c13182a1005103a615c82630581034e02782f104ee0b44308825504b2030c21f920b22da0ad498e838e812b013c00a8de32886018c27e85072882098c30882cf005209dc12c963726ee1704a66844522da4c740408ddd018253f2003c0d3000e00548288293060a34246bd9203090e01dc30a84e1092205dc95e83ab012a1c1c152811902d6097c12a8e3104d6020a04ad2bd055a096413580830c16598a041c3d70e2501c602592cf0382375412f804503fe01c492c4077802a41441828d091af6480c025806326664d9c02381ff1baa01dc12b8263077e0bf40b380c9010604ec0224077854a046417e80c91b21011e13b85e6800f001c18280d31a1200548288063008e4bcc4dc966316e20364537855d14e1011e14980d300ee02547a98611008e0e5c074810704be0efc17e816b02ce032480c83ab26ce0fa4022410783a20054a2081071c6103a602380771ea6184400380d30526005482882af2b2e096412b826b05ca16a47ad847d090a14ac30a938509c207b41d580851ab602dc0cb8d76808f0a4c00a905101a601dc7a98611008e03a421784070816472423e83ab02d6097c69440e9808e0c140698d0923360a4c003807701d23d4c308801520a216a423e84850c2a13841d5816b04be095413581cc82d707fc17e80c90109011e0e8830501a63424149800700ee03a404a802b002a414402e806302ee0bd4157959704b2089c17285a9090a185411885591de6129c0b58046839b459494c40e9802a414497d8f5309fa07046ea82cf055e096479484f10b52121430a84e11de64c0204ac077000e0c140698d090526074400a905100c618a404a80e918c6319487489a681d3074431481770a8a26cc4a684390a2102567a9830501a6342414981d102ee375416781ed0f660abc0ea8d5304b101de00a9051052617d4003c0d305264ccc9b38077266600540318f53220252cc1df82fd059e059c06480071de6011203bc30501a6342400a905100ee4af403189b92cc617dc5ba40778526005482880e91af2) (ReplayFast.packedGroup 6 0x3d841f4964306ea4b7c775407180e2005c0098211000e131417281f12d0e3edc12d86870c7e0952172c007098a441c10882d101ae1eac463825d1ad50b46456855f11610ac615880dd056b0cd43d542b1aac20374313407183a214fc87f80711fce0202038c007098a0ac415a406d90ba10bc16782990be2162412d82d100da0b947e1807085cb403c9cb93f31cee2462168c0071046001c5158ac5177a57f45e742cf84b2095c2d2826526ae1602160c66701ae189a15bcc630abe319a157c00702ee0aba15ad60300d90ac6158855f19a621e45968ca1196e0d342b542b19526035c59442af832e206c6b48ef329cd0ab647c855f11f50a86a1e841f083649ca14ac0db197d0a4e247950f072500fe6f48ebf275e00fa143c5bf083a1602139cd69032e35820fcc42f21e502260fc80888473149ca4f8044844f140c26541ff83fe3542102cd7b240507fe20d83e72bba0e8ca8891092b960304af14015802a0ac20fed0af04b1001e00386d683f7037c4fa846513f507d61338257024e14047c891570c261374a4441d98566426a080c4e10201048e15980570245075e2b08567153507362b38194838315844f341bd870e36740dac31d1b3e0c820d1ce0b151105c606f89fa82db2a242af8a8482d734244a940a381ae028a0b3c0d9119d01062818041003a1722065c5610ace249205fd671218d00f644680db1101001e0038081019602fc01e82b321be442c16e93cd05fa07d4992910d029102fe15b8f0509223d9caa19091017d04f645180d7117902460488a6e820f29cc06b8b088123035c583403d8bca020401e850300324c3420f8091091e0164a1b840b063a03f6324838c812302443a240e981ae2ba2048c177060a018c048803d0a06132469086250a060064986841b20a259cca20825f0102032c0039091083e03a420595d708de0d8c18e839507d6149c0cb81bd05fa0b74156925905da01443408d2d0c7232d43298237268503a628180192882097c04080cb000e4c34848841b00c610bc074845105320ab433682fd063a06f41a187a10c820caa048c081007a140c00c930d287a03f4690853f21fe024207ec0cb0a060064a20825f008e0bf4986841f23ce0d941a8836881230064828809104d6114c6718ce90daa03ce65980eb8abe32da074c0630806550c05fc0511f1d0246061842f012202fc07481a3069a3e746fa80eb165103a654680d7164502fe3f380d71001029e09e8b0e812301b403881a3069a3e7498d8df50abe03ac59640719516035c590406d8ffe035c3f2403d8102032c0038063007a01b4247840b26ae0f64038809118a101c604080cb26ae123c20580710123049c13385a51bc901c6040848f00b2032c00384092122044408f9543055a10342058459085e2d0c2958d9b00c6480c8e49019071a0ecc053832d1ba61ac434480110e020dcc2fe81b500e2162c889407181024ccc05f84150aa203ca036c03d000e018c182817700da01c4048850109920204065800721023804828800324b2049c133817701d102460318c5918ae308461c88ed07361894b1183b50cd618648e491cb085e0f348de80910f1101c6036803d0102032c0838ae901ae2942036c06d1a4201c2036c0fd000e00f4036816702d6054c0c5416bacee139c0b24167991a382c63741659246249207ec081019603f4083c12704ce059207ec0fd007a01b4269810681fb00f42a780fc82cb140418293570a7e37942d184f6820f001c083415999660e5c8f04107820e04ee53d80d71621041e6678349036a11bc698957481fb01c42fe40b3adbe2bda01ec081000e018c2b4803d01662d0c2478bf100b214ac20592032a86522c217901927da0e341d9832d0d6e1abc1ec8d630daa4ccc83a855f04d6338c62a40b3807a020407e85691a421784083813b00223f9c05941078abe1cca082c56908e903f601e8d210102041400380fd020e13a4b3186a91a5a04ec0088fe70cba16d425889c2827706eca12834910e104b665b83972409041e2af8647152d03f6040803d020e004404180fc820f3484041966301fa3f9c4d740fd9a421b5432694d110a22bdc9338a5e8107157c37c403d8ad20204065800700c60c1427e80831686123c5f880590a56102c20492032a86522c2178459081a47248489019055a047c1c683b307aa029c1968daf007a1ab435883d906e634543809333017e148c2a880f3183e0c341a5884081e708442a640b381e6035c2a940838ad234842698083002202cc9a2848c816704ec0c5408389fa510412d84d31a4215a404080cb000e05dc05980fd081a102420390dd020e020c20b80f281fb15a49a28d2109fa15cc2db812d10823f9c07e8dd50382020c1238feb284904b669084e90d5204b2059c4d31a4213f4059813b8abe157466e412d8376291491886a0824b09ac671411b8abe15744934107890e13f4a20825f0196018c028925908a21c1c17e84e1023606f49b483cd02e2369405840e9a44e09f481082fb0409032e1319130817f05940de861e812b11dc2c1408780c6516a040caaf00fb03749e8407786923c7203ac0dd13fd01c6108812704ce33ba037c5350ae9012e478855f11d9001e0bb801500ea012c03780070a064c3473d94410836098c12f8071077e0b741568125090e0da4b1f84e480e3005432c93b7002a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0839663041e001c2628e3104b635ac03280070256045c6a780db10d240245e5412b80ca045c4b58294822f2a5c2b38a82820f001c26296631c62096c10780651ad604546a781f10f6a3834490855f12390306718825b12d61cfc6a740bf817e045c08380c1000e13143829603112240243e541078182001c26286d31a7a58bc4eb40c1800e1314032809f813e030205fc0bf000e13140329204817f02fc00384c5022a1c1444840bf8abe158c00384c500ca277c4f08eeb22763834a3a82ec813701b404d835d000e131405f8107086e001c26280bf0ba2041e03283971c1656bc63e40bf934e001c26280651c1626d204dc06d01361bac6e09663000e13140328e3104b602fca3a8091820e157c04840bf841e35ac0328d4f03e21ebc706844a813701b404d80be822f001c2628065018102fe05f9663233102fe00384c500ca02fc09580170182045c06d8cca822f2a240eb811714fd04ae00384c500ca0304718825b1a9e07c40ae8916818344e44ea40bf800e131403285670abe030400b809f0256035c4b58cc1017e2c2a095ca7502da045e27f80be8183159c00384c5013e38c412d8d4f03e2382c481409f8ace479204dc18b000e1314032809b28ea04b42af81588137001c26280650136027c1cb8e31121a096cb43409f800e131403288971286272cb10968704ba279a04dc007098a01942b1855f01360e5c718820f04b635ac04f84191c1a0c6c431409fad0e242204dc007098a019404d84191c1a0c6cb1089c88137477c53d8397127d01b6036809b013e0302082c507047d027e21b809f15e60c0c0958d09020a159c08b410580ca322204fc09f2b8a027c0d98401020a019414c8166836706cc14c825904d6037c67688ba836701940b3c0df2bde2bf2082c25904d6041408b414d80ca56c2095c0652b62037c45d870515f9045eb018eca820b1b5470c86af19d2065c0c092f904160d0c69b409f98d201947058c7c813701b404f80c100ca026c0828117193e32842c98b04822f04ac0ce81170b4d04ae17f8d0900ca04ac06d87d3046e1faa095c0df1005043603281cc820b0bfc6848065020a326464d873910b104160328b19199608dc664409b820a043408b93a70135045e0328620821b4ebc0f54105820a0434b13806501b618eca72959a821b041408695d900ca18ec003817701be1c7472c410d81b604160f5962700ca07440bb8105151229d45088477053e213a082c065020a53940b3410581b22e42060c06d0299027e17f806d03a2001c082805f00aa020c0868017013e13fca4d8d51260e109ca889109080655341fe845525420304318812b022e0804058409f874634fc1e893af036613b404f833309423f7c8a3931d24d204ac08c8da10b8a397a0d9c3a307a2005c17f8d5109ee06d40de84b3263a4422086d3af03d64ebc003817701be036c44c871d0e4d041617f806d020a13fc0a6810d1a124ff4375806501be036c4fb87d3140607ec1af81b30d750436375810d03d6037c9bf8065032a036c10883b508e61d6c44c41ebabca067408dc11b01ae1c9c460411b8e4e229a086d62728cd0416036811b029a0bfc6848065000e04140ca80db01be159c086414d800e053208dd4672c4e020c0328105032a036c06f85670671041603295e5198e580a038c28d0a4d01b6038806d060a074408282b102360aa468481eb291a09b403295ad053e0364af587da84db01945b58563031507ae0038055060a34240bb8d9b17e2123c2058409045a3774148841d1b1e4f3432a833f03d602c410590b904520bec11e93390a46095440d825b1ad609b46e142a982360f641bd411b85620194182811b1a120aa46338c6508c22122154c305023634241588065055e1be410882370c322bc420882a8855f214c638819d0675046e158806511421d8c39586f8820b44ec21184ff01060194082813709e2116c16c879e820b0194775913b28ea532c840813f230501c60368071020a001c02f80ef03150416038806d0106001c02f93af03a20344b09826b022a1c4c15a811b033a59fa038c06d060a01c415881051a1201940778065055e4e9c47941058562019408282b684db214c13687f4820b019407782111d260c82077c751020a16ea038c06d000e01c455780ef000e2abc0e8961304d60b94389433991321c1450142e581b20a220b2c0650989046e08d816480e3020c03893b705c901c69db80712c4e01741828339100a591470587f88673035c3f48fd706721f7215ac62b0c0501c60419627276e0b9403896b90fa60ad440086fb100901c603880d7274e1ea2172c2e52d72580a172c1392c0501c606b866680db01c403680b28563001c0e882e480db0ac421184c309fe001c02f8eeb22764ebc03642b1a75e001c02f80d1022a001c0e8961304d613146768007098a0ac446b435181ae22ca038c07106830194041c007098901c60388083060a074400382e51a121744157d1ab11ea382c47d4083810601c4157835d0ba20cee1aa8efb27210ab62178ee6810701c418281d1000e0b9419d8d090ba217f41568083274d0ab6156967711e90cee038800703a20b9419d82b790920adcb01433baac20c864258e0b10a90b9603c8bb080e301c470682e50637005c89d8eeb05db108c27f806c85d309ac14d42e589fe4c842118f011b2e) (ReplayFast.packedGroup 6 0x5792073c00711d1024696a8934806700cc0c5406d83e239aa019c0330dd600cc036808300ca024407380ed01f2013c08581d3218e1aa4a2d848f081208b420680f28217516c8408293091e443c6ee8649255a042c06b893512d629aa085c94f12d62c0a07cc0e701da019408580d7126a299c07c8a728217039c0768065129e2bfc58480f9841e4e4ca5340ed860a342407680d72ac21fda076d5610fb9039e18380e701da04f40f880f91dde459a07cc48f07b20164204954302220a9484840ed81ce024409e81a30d520494a2d40e781ce035c45183dd14cd039e78d8afe8123019404840e58abe29ba050c7ff01ba203a04dc7c702261ec2019c0830066056203fc7c70ace1f4203ec3810ace070201ac34b077100ce03680830136028401a807d006500de4b4900113a900ce01b800700be00cc34090c700fe159c0ba894312ba001c02f922d245627741a18d491ad101fe003805f13aa158c4e9821103023f3c135829b139900ce003805f0c9e1aa403f819d069600cc8ce82111ad6039c08b407f800e017c0e6807e80e7036c039407f8d1200dc003805f00fe039493f80d71272546c54340e5806e001c02f8303042203943ca85bd0a0e58dc13582bd077a24e406b816a81cb25ac4e7407f8d52001c02f87c70dc225ac03f407d80da026c041807d0141030606d959e81470674b00407d806a0c0c684807c80ff454c003805f060605dc43382110b7a37b42839637049609ac1a182bd0d060c2c1d9842f072a55346ee407d800e017c072811680e757942b387ea806f001c02f812b000e017c0514035aa5603047b5807301da001c02f8035006e036406e81e0806f58345c54035a2ce38c412d82651a9e18440f6807d009e203c007952f00fe00d401b8d69170503b6a95800700be123c0e583b90d02431c1a180ed13c2158c954895c81db123c1498ddd255a275a039c0c100ba0c0c684807301163daca95800700be0c0c18380ed021652bc0cb80f9021f205caa7410b81160c0c076811f01f303e42b1963501b21faa07cc81301b21fa2076c17b01b22032039c3031a123daca95804f03a205dc3f78d9b091e2fc4205840907720a44116840d083a0d0c9e68655071a0cfc1ca8073061e02c4a5782290482065c2918870818303b43408307018203e424782048183001c02f830303a23424085961304d605fc0ce80c08217001c02f848f07720d2c16040ed800e017c18181cb01da03e60a1800703a2017cb09826b02ee08ac07c9205041e38c49c1828504d20b24b02810b021e1d0a07cc00703a2584c1358211030219f467e90012c0903b600381d12c2609ac354864f0d120fd468480c1033a0d2c73a919d006653b418584a30ada03b407c40c18cb6199a050c06d0106026c050812d23560304003805f02cd03068d5952b000e017c0608681218e223c44b856302f22252060c1cb2a56001c02f80c103ae05a444d8881116208cc45741d789f21aa4344800700be0c0c183817722a637b442e954f26ce1034306842f061e0c34196839506860ecc894824b27820e320e5c6a90d120164247840b081210bc20684348183030444741bd8c46159c2b28926836b243c2b3891a825b04b467341a38d1619d4738417985d2338a08fc4f900aa0c1c08f412d81421aa4096812502f1047e42e840d083a1084306811e82f346acaa9416981b20d42096c00700be46ac0b340e581ca036caf2412580aa0c1c84083d9091e1024a87840d023f5444079d29f061d0286003805f060e028408f812d0d1204948d580f2824b01640bc411f8cea1a2c8638e7102d103ce32d82d08143001c02f812d01e60154003805f060e07440d181b50d023eac0cb80a1024a584a050c055060e123c2cd840924060d0ca1e9019096601141c680a1023d06d634481790cb5068e8d582d082f3123c2059203085e406420240f3800e017c160819d1f561a243548e75233a0fdc0ce8fab0d1239d421786a9233a10342039467033a001c02f8fab0d1239d4217910f198d026e04d937f0106056404d808300da05e4a9880f32a563dac03281a3036a29fc2b18a7c836b01940d9c0d70395068e1828065034629dc3ef954f1a1210bc929893683470c1403281a31a12035c586895112ce553a0d1c0d70ff105e6a9880f32a5605e403291ab121a158c485417980ca05e445281a314ed05e6032817901ae2c340d1c5070b7a10cc676417981ae22fa079c06501e505b61cd83f882d3224c2af88968137020c04d81598daa33a467186d31a7a05e204dc06d0106026c0b4840102b105a6036808301b605a2072c19d069652bc18680e301ca452a0b4c09b00ca035c7058b1e82cf24442b3892082bb24f497c87e481373dac1ee8397060a019404d815d02ce382c4a141679a12382c3f5415d9c1622c204dc39700ca026c06b8e0b12b9026e0ae830500ca026c68480d71c1620120aec19d0696192ca5786ad061a3db473a409b87ba019406b809a82b301940d1412d814604ae0eb816c8147036c05140bf849a159c2b0887c8137382c465406d80da026c05f89af2cc6001c262806518ce159c62e8a5701ae05a205fc06d013626bcb31806d013602fc4d741078ade31ec2b18c7c817f083c00384c500ca4e4c37880bf1912157c2b183bd26ba321464386170b5d02fe00384c512d631fa04dc09b00da)) (q (ReplayFast.packedGroup 6 0x5644b28167800e1314a9589d6829b002c00d8063029a26620acc007098a4954249917682af13fc775842305660b3a0aac00b023e053c497801b2d4d053e01381db0a02099c83982571bca455c2c3414d8016001c262801b132e54ac4cf4147824e099c89881db04f207d209ecce1000b001416f81a923f504b64d9800b023e26d44d6834d29462532095c00b0532095c12c825b04d615c42ed8212823f4edc8b3411ba6ea533c13c91a923f6439c12c8005031e3382078c00b01e1037e50180df151101f6a0f8f2680e701f45ef405f876201b2005c11f0236017c08f811b00e6002c08f811b258a017e065905322324dd4adc400b8236001c02f800b0256036408d800700be5302005c00b0236047c02d852b246504ae2968b8c8017517408f812b28ca002c29581e88257001c0d0811a823f14c408f4125824a5214013411f823e33c2092c59d044d047e08d924f01a5046e96492bf0dee14bc02b95668227503ca7e803b0b8a09c42d84111a0923bcc9a98044821b004c88183a11ae9042e4ea8b4312e504061359150811352c4189407f80a644741e390072962483c24b95cf098e3fbc878400b80fe14ac005852f0a5a0404a06808914fd0406296800b0a5603ca076d335227a3f8a044c0d916ed01ce00f942b00e6301200fc00700bd002e03f943b0202042c03f81010a5602243c39053021a002c0268057036e086400f84eb1f32087c0ee81df05fa3a2416584950c01007e086804d002306dc00881ad003e03b42bc410d89de055c0aa81b68113040403f852b00a60434829903f044237c40aa81e701121e1c83384f3037d0436080810b800e0f6a080c07f02ca57ec29780272816138a03fc52f00fe001c678805f00ca14c45d240f9860a37aa079c19501e62a245018b4301ba286a079c19501b2035c55a8b43163d01fe678807f01f24b24079852b004e06b4008830326ea402c87b8e3b009e36347a981fd246e05cc12883ac81f31ef496440f38a622102076d23b21b204046fd407381be01ca03fc531258e01fc5f1852f17c254e498a40cb82c6009a057c051015d03260cf819d10ed02fe03181951eb102b68bb960724a9027e7368f231b0d026e51a80d9168d01fe06f8acc80fb001c5d18065186101ce070924f154101b61c890bb071d00fe8fe8390807b1a247988eea807710fc8ca4037a87210748ca401b810600dc019801b00760434b31803d021a00fc19a813106b500fe08680df274e220a01ec10d2cc60c0401e8073021a037cb0187ba807b043401f803d0dba358c032806d112e222cb0c91a7111d01b606f80ad12a100fe0869602807b1f1405687a68077062c00d8083006600ec01f8131007900fe01d801b010600cc0318065060200f40108e4d155e084401f896b272602fc06e82eb07663a54585403f80c6458201ec063042200f4718825b1ad603b201ec38b0f8d00ee00d8083006600ec031821100ca576c0f8806d03aa3bbc0cf864513aa01f44e6951d255e274a01dc0330036020c03180652bb607c4393819d1dde01fa00dc0830066006c01d810d2c060c046848e10807700cc00d8083298e5584076401b8066020c01b801b0316019401e401b8066020c01b801b031600cc012808300c6026c1e382eb013e07c401f833d00aa1bcc01d80af04161d3c036409f80c6001c48782111796495a04dc033004a020c03195db03e2068c01f961b2a6100fe03280630a1a142487786e48037019400d80df007a580c1e1403d81be0fec2b388cb034605b4354830f162a0c341ca83c725ee0d0c3ba401b860e001c031830100361c6c6c540378066020c01b803d060200fc039c0211c9a565201fc10d01be036c2d380070d9100f60198083006e01cc01e803f03e20534384403f80e6562c01ec0c9007a53940f8938d00ca159c2b2809f09fe00fc6f481ef072a05d40a78cbc807b03249c6806500c6026ca9e957b0079032600983010e36565204fc06521de0ffa04dc063019606f4286814680e701cc086833480e7018c03994e51c9101ce0328072806f00cc041806500c60c040e8809b0042027c7268037019231f45b08c75053e0844175836119e60ecc0b78107113a3f6a064c021060239340318359271a0324ae08b79198a14343c28ca30dca5ac201bc0210602027c726806500c600dc63e8b61233e1a1c67491a6806f00841808e4d00ca018c0e880c90a1a342410880f30dba55ec322803681e7019434e409f80ca018c04f88f704224e9c0f8816f020e01b4877819718ea0d846b4409f80c64e3404f811101e62734b469686813f018c009938d06021c6c557968521de3c4a04dc0330106018c08582110136027c42691731355027e031821100ca074400b809f01da067433d817d1ac603e41d18f07197d03e60318367017f273465194a71989027e0318065033e19ec4b5809e8137018c088809b01f2067405f4111833e046a085c03300c62bcc01980250106042c69f80f981f20cd40ce806500c6001c393839d037a09ec0da40f980ca018c3d8886f0fc203e443386fb274e065c1ab886b1ad21b82085c0330106009469f819f00c6046a07cce6f0f6103269c68021060239340038177028e3ebcb0986d10e161a6406481c681e7018c47b938d121d02fe47b8d111355026e0328063000e213404d8867017e09ec37040ed80c6) (q (ReplayFast.packedGroup 6 0x516a09aca23256619c46748e41146a533c0138a7102c6158c3828a468147026c05140e78b66383427f85ed0b7a05aa04dc4230812026c2118409080e1304a3a80330baa13fc031885d08a2137409f409b8066175409b809b09e20b62051c423080e10bc2d98e0d09fe018c039828101460de409a8e771b8628ea051c5b30846101c21784ff098a39dcb118a7680e7108c2048407098200cc2ea84ff2642018ca6784512512445c22e858704ca184a019c42300c601cc01980a32276101ca3a85b30982039ca658451210204fa073c1c3004d028e0398137054e5774019866309fe108c990913b080e16cc1c384830712009c0518318813713fc211879f026d00ce0198a4300e700cc2118f0500e6026c1a1831f004e3ba204dc0730e5204f403980e700e6047c0dd839508463c140318165013506ee039811f0e52108c0318eeb2276380c217846f004e1e945fc83b7064e3474381416583ba0edc35d86af0d9a0c9a09ec7a501cf16cc0134073a8ea108c7828663264244ec20393e1090a01cc32480a3931a0b9a039c4ff0cc65214211831927c23dbc990913b1b323c1424282e68067001c0b2800702ee018c0198a73177e028c00d80731c1a04f442d825b033a06ec13580e68377495427a40e7800e370c5df40a380c600cc09b853d003630c2019c033014658847068864814713fc211813701461adc20483871dd654ec18c403381ce09040ce8423080e102421780a30d6e0cac1a18b7b072a00cc1c381368067028c3608423081211bc0318033029a06ec61e4241833a13fc211801b1dd610bc73b814d189d028e706801b01ce028c42384692c422192051cd630cee028a11fc1e3106d08de0af8161032a006c0ce8840846734f40e04229a1c6009a113d3252a524c7c291422185fa07dc0764141890e05046d9400b801658ba00dc00b0035068e00581a2843f002caf94033801600ca10cc00b0a71084e00593b28423002c9ae420f801646e2090c00b024103fe00580fe840f002ca114205801639a2100c00b294507f6005942483f7002c59c41f580160b8a0f7c00b0a3907ae005857283d3002c8b441e38016580a0f0c00b1d19077e005854283bb002c7a441d980164c420ebc00b295107560058fc883a7002c38641d1801618b20e6c00b0db9071e00586d88383002c36941bf801633e20dec00b1b7506ee005837c836f002c2f441b5801615220d6c00f00b614f40ec93351fc640742e682a324e208ba0d0ca3f01ae2b5a0cad3d517cd064e2b1818b801606ea0b7c16f1a11060e007816f001905e60058e1882eb002c707417384e20bf20b7c3050dad042e17085e6800b098c133810b19c2001412c4099801602620b6c00b09d1056684290d305f9055600586d4823743b46c491311b4e184a01ec11f00c602b401e8507023647840aa84f90b7a58dc42e954f080641347fc91668237002c056803d023624bc00d89a112ae459401e80ad0ad2046c497800709a9046e013810b835e046a01ec00b007a047c08583d70daa1abc03189b913c254544ab403d801602b401e8127125e006c08f89e313c2271446689a0824f42d4013410b821627140ac803d1c1a018c0939677134d049e0058159024e3c444484159807a3834031810b024e05b408f81d302b2158c273889482db002c08f8063136a26fc4e5956d112d049e005810b007a41f4262812700c602b427c8155023e01340b682570e0e096c9a681e303da05843388d3d0d5e1b4c0e9819302de27a4a8a895c82df158c4f0416d801e013415182ab05664d5c0b481f7167505a617e930f0705042e0aa939b08de427c14c84710a7a464c715811f07ea47b4085403d82d200f4497416b88463bac89d83630b02081c9fd4169815a018c0139375024e142c0d784fd02cf18dc09690431de60fbc1b98f4f0f4104b674c91810b9d00f6005811f00c6001c00d84c5007a0f5c0b3812d2c061efa0b3c00b000e1314b0187c2825b002c08f803d07ae001c26296030f9e04b4b3b87c4825b047c46687d0807b002c00384c500c602b408f815509f204b4b018cf909d21f0c3e887cf0d7a1c0430c803d0f823a34a1281970686233400580ad023e1f4403187c30f8a4eac1da8aaf0a9209fc3ce403d80c61f0c234803d0f8904b60318155000e131408f81d3025a06747b5814d02b326cc2b189b4829b3bac234842f027a096c6e1815f04d619c492a86af1d0a0c5a09ed1771552095a096c7d10ac61f3a056c0ad125e001c262812d033e3bfa096c0ad125e04b40ac9166825b002c056892f000e131400d811f02aa267c4d2893123c2067c2af866e815b047c0139073015a143c13c9636815b002c01380ad0032140ca20930d081a096c09391e1023e0f5c36989d70db63a1c70a40ad823e02b4497802726ea049c8f08183029a095412c90d5075a04b48d9813d07ae002c0dd8dbd082e1ee2096c00b015a24bc0a68259004e4dd412a83ad0306049c839811f0b2a26b43e0931b079e04b20a6c00b030602b4497812723c209ac13c814d135a2534b3a89b2829b02b4497811f04f209ac0c1814d13ba2554aa389da829b002c056892f024e047c13c83d70daa1abc0c186d31a2a47841a490451252453c4a04127804e05541a78126815b018c0a6816722d6001c2628063015a26da0b3c14d000e13140b389ad033e) (ReplayFast.packedGroup 6 0x9dc06682fd05464dc2033c0cb000e1314048807500fa019c0618065076a03cc27884ed152a2a2c54985bd10ba553c3069637085e0ee4135834304e503ce0658007098a024403a806100ce0fd40618065281a2abc9d5910501ba1ae478e9623085e34541a38345081a35e4205830f084212641cc84bb01e61e643cb843a81e70c146f689fa812301d4030807d0056019c03180c30196001c262806514ba295c3ed8a6124822964531885d2a9e141c2de841d084218342178445220a1394557836d1ad244a408d96370246011c164940880eb018401580670196018c00384c500ea158c048810f14ad02462b18063060a032c0798a67284e228c048833713e903ce2b180cb03c2065c0fe834301e501d6030802b00ce032c00384c500ca1fac5328a7f019601940318a7300ea250c0b79579116101d6065806314e652ac501406180fa00ac06580c3000e1314032939b091e01844668a910fd62a6c27c909f05460aac0318a730196280ca5589432b1e4d5c17d816880c301f4030939b091e01d4247853d060a37b47548a00813b086ca8895d280c34e6c24780c300c101f603e806314d901f603e809c821f59dc52c409d80ce297a03ec0cb000e131403e81fd068607840cb802b013a03ce53c8309040e0574455409d8196001c262807d03fa0d140f0819b0332070468a8413037e35cc9cd909f08de0a6404e81b703a6074430386090c3a186c3c882ee813b14f40658007098a0194079407d8196001c2628065013900ae03380cb00c6001c2628065005605ec2af8a731ed62992015c02b0196001c0f184c48057032c0338007098a018c032802b14e601f4532402b8196001c262802b00ce018c061806502ee158c0ab8a6b14de05345389153021e071411e824301ba4c9450641578ac6032c00384c5033a00ac03380c300ca05dc0ab8a5d14c24904531915301f216f4aa7850704960ab4b1b41578196001c262807d869601f406540678196019c0098156813b157c54b406780ce00240658063060a001c2628065013a13ec0c1802b1a0e0dac6ba8eb1072a12bc0b181c30a0e0ebc1f58523032e00f409b8fb129d61a042058d2d085e398479e8a6682c7058c08641c380ca0a240df86bd0e02070ca39848b126d070e7308a7f14fa072453341838196055e00384c501ca00240ab855f1525055e0328a9681cb032c0f187e4813b030c545406781862a2c04e80090196001c262806500c6030c0ab8d752012060c1ca8a790776079c072806682af032c04e808b08f2018c9bd409d807a032c00384c50186018c004805d00ca027402683051aaa055c04887eb0fa610f406e87e905b62aba0abc4fb002e07fc0268d551cf6440c0ab84e50012032c00384c500ca06740bd8289261a141c07c82db06a64fc40e185f304d616b46e18fa70516096c0f6825704ee0a8c8e7959c82f7078c065409d860a032c0328a9112762a3404e817a83cf13ec0048e61040e1aec144850703f5060e10b801700c62a445398a0309f6440c0ab9009077a52ac73d84e514fe2a7483481f51f7e2aba0bfc04d0305053616b8a030ace27e2061c0cb000e13140cf80c31b86096c8bb946703ce032c00384c5033e030c6e1825b02fe358c8bb806328b6096c8bb86ab029a00243a38a0a829b096c8bb80cb00ca19ca03ac075142d030e0658007098a01940f3811700c629b40f380cb000e1314032826b033e3f140af86770ce21abc8028217007a014c0f7855f0d56030c0a68a5e818714541448a61018635542178e5d0fcd07be031851514e61aac53280091aaa0a243f596650185079e0658007043e1312030c0611425077689282df256a102a0e1d3f1088a57b20ddc4db09c21852065c0cb0d1a094c13a82ab04b1032e065868c82e7158c10c416ba516079a0b2d09f055605cc12a41638906418c34f40ad88f613ac27080ac81930194064415989f60c520abc017093904fe004860e824f05bc093413d83de05b209bc02709a904d629e899c8213002452840e781ce2f72081d3a1038103ee7f981c081cf00240d040e3a14611aa067c05b0a7a115c197907f093612a407d40ad885a50e2051c4d71c01026e011802681270c049bc408d800e09a2019c4f11cfa14ec011850300323634a478f531f3606140ac400980661754004808d0212055c049408d8136028c1328423080e00cc2ea84ff0119002604d84230146099420380330baa13fc9908009299e023694491170c25002604d84230146099420380330baa13fc17f93570b024a242d084f70a7e108c04d840709fe028c13280330baa4d5c9448409059e40b417f85810b4213dc2cf845d1c1a040c004841909820a9c1c4943907421d5418c837707e20232049c09b0846102420384c11c1a00cc2ea80630c6a0c5c24c964326e50236056809301c60232039c7a50036309a004c0a304b6002403940a38846102427f85890be2095a039c09b1c1a51d43d485b30faa00cc9908073299e032c3f4872b0fb101ce2d98e0d0faa018c3ee80330baa1f5c140801b029a1f62004c5b3001209ac04d8073014613142d98e0d0502108c203842f0066175427f8e771476006c0a68a4c8147018c51a801b148e495406782d68013108c203842f0b6651d4019932100c6028c51188a3026a29ac0048a3501ce06740bf92d914e1002601386430012)))) (q (q (ReplayFast.packedGroup 6 0xa484f82ab001e00fc02f806d09ae136414b8429008a03040d681f70706532417e828b0b090116065805b003e078c09a8106801f00a4191804d0076022c065817707a600dc00f9357008a4e6c241805b001e04448b6902a808b4e6c241847b08de032c0bb83d30c22427c15582990646022c00384c500b614f400f806b266a05ac042820b05f60e7c8b69083083a096c2038d6b200a53646e8804510ed01ae06581ed03ee0e0c0b4826b09f24b9c7d380c9033a0116715887480530c8c026803b006e019ca33808b00f64e6c24180cb02ee0f4c02d853d060606ec014861500da01ac779816b008a0bec841407ba736120c0888614807701341918067006e1b5c29e84a10606032c0bb90492736427ca7e807b1de60bec2ab80910a2600ec808841d04c2555a048c5cb0a4d00ee00381770a0a03da01bc04d00ce016c29e909f006e519c9cd848300761284089807a8077519c9cd848308f6427c15186110196007c0ee82ab004a001c262832300b614f40bb808b012200eca1c8113232a01b4a66955d085a118c17e8111072a09ac28381f7266a082c0c086810cf21aa469e846d10363f3457c80dd16cd024684f82a309c20e7c8de907f010a10bc1d981ed03ee0cb40b2863d0d59022e02d853d019605dc0c48f3f217a41fa03dc2a305560882022c05b0a7a0c0c065800702ee09a414682fb051e05ac022802900d500de84f82a30556013429e80cb02ee454c17e81f7266a03b4970803728cd017e065801f07aa111a01fc4df073e00fa01bd09f05460aac8a982fd03ee016c29e939b0c22120c042839f006d013603380250196001c262853d0606017c026807b1bda036429e940d28da14f4a0680cb2a5658ca03dc04d273611bc84f80cb003e0a6429e940d00ea01ec7158b8c80f714f4a068b8b00eb0364012405f80ce0c8c02f807528ce14f406580071a0210ac11182f70f2501d6065801f000e05dc1e9842b019d017e03a805f007901d6065939b004a427c06c82a308f6007c033805b2916428429e8b43000e131403a80952c1e2e2c03d84e109a20f041f695d3013a082c886816500c2096c6b59005101901ee29e8b432736016c06594fd0076044c05694cd01da03e413581ed25ce54147d340758a7a2d0c02d948b003a01d406283c105cd01d69cd847b0196001c1d894fd20fe038c088405fa13e0a8c155939b08f6019c191805b0a7a032c045805f00ea138412a8101237901d6065800702ee09a410482fb045e4cd2033c02500ce036403a4067aa52019c0484075818601ec03a80250196001c262805b0a7a007c07093af01ca037c96e9245039a193c05f963881cb14f406584fb21fe019c46a81e30f59038603d80cb000e131406180750a7a007c07280df21fe16ac07088d911aa221420787ac81cb032c00384c500b614f400f92dd039a2df408a88d281c314f42d58163119d037e468811516f1030e03d8075004a032c00384c500b614f400f805d01222aac9cd848301b2030c086963b039a035c21240c380f6032c00384c500ba024401280d900b614f400f80952c1e2e2c87f9639017e193c922912d101902fe05f855f171203249ff8814817f2e14408819f27fd02560bd880e812314f4065800702ee10ac17882f70f260f4a03dc53d281a0024a33407581b60092033c05b0a7a4c1c1d193dd1aa211e49f583c92499009603a802526fe52c4015946680c3141c13885c32c6d0136a589466804b00ac06180cb000e13140328061004a2a045448a870ac6013453483b5088627e2026c509009a296c0bd87e1004205fc048404d81964e340f187e0804b009406580c300c2001c262804d00ce591c032863b00f6295c53587a30fb901ee0e08d3d019606740f4815f04d6096c03d40258196001c26280c300c20c8c03384730196019431d81bf0d7a41640268025126624ec0f19472804b032c032863b00ce013401280e1155e09fc79b81712c320d5c0f187da80cf032c0328a9d017e537c539404d8196019431d81550d5e01345488a9d1ee229cc284817b0fd600840bf82131161013606580650c7606fc35e847320b207640268941115e05bc0f187e8809b06fc35e847303b241643748067009a228c45496190f510136026946902de1f92033c0cb037e35cc2a58299038234f40f4939d04d65972030c06700c2591c03383b50196018401580c3000e13145408507012a2a1406f8a5b01ca1f8407a83431ad244a40cb855101e6075c33886751a7a24e43738d2d038205bc0da88a70bba076207ac02b0196001c2628067076a019419486af022e0552079c0cb000e1314283802b02be096c866836f05a503960ce923d24721ab42068d3d0c09037e01580cb000e1314030806701862a042838095150a0ed40bb829d0fc217b40ce834306521ab435886b71a7a1af46b18eb5275605f40f68a1104164c9204ac0cb012a157c508815500ae037c52d84fb03f624e46aa87e108be07a206fc0cb0abe05543578eb3076a48f418487e1114e05bc49c80f513f1024610988a680cf019c03ac02b1505019e061817114da01840658567000e1314b0c80e480c300ac0658007098a019406f402b8196001c2628065152e018c536807500c201f401580c30196001c262806500ce29dc92d87df14f629f4aa785070b7a454c42e8445087e58dc9b3842109ca) (ReplayFast.packedGroup 6 0x13e0058be6806b002c62440318182002c018815b000e00d402b88e317ce515402781a1007a05bc41992fd00de016a02bc30500ee00f402b955a80ef00140ad800b1a82013c34488eb18a60754a2a8c50809f0d246a083bd202a0854358868903be197c32b8cfd0e02052c04b876f0362084411a82bb05aa18cc1ef85df03e61a3c34986910e32198434d81510176069c09e40358062001c060800b060a312448c8c0728aa015c0028ccf007a3344a6a812119a6510c65540318182002c03b80311892246400d9443009e301c6698005095a33440b988708063131401883492a56166cb4480be80630d242cd809b004e0154aa984ad0142069403d86ab006a07b43288677090600c495980b704b6095c08c90eb05cd01de26280c1001601dc4758c49186e54ac5f3802702de4bf442040778182032401380c3155e392c03b891925fa05bc43840c980361e9403b8c0681874edc00280c3069201dc65b8cb504022c3a061ccd119a6133465540c1860e002c90b80c10186009c26280050192033c65583dd1891033e183800b0692032c9e9942f186d032e0d183dd0d1232d48a78b0e819301740058063290a0f645c68b570e562e2a061d217155e0304002805d060e002c03193b7018631246688cd31f7612041ec8caa81874edc0a380050186336407840c3800a337466d855d01e103060609217017e301c1a48f1d0b361e92060c00b000e006c262952b189102fe0058b5700362d22034c007001601a205ec00b03da06546ea8b9a8173002c3b540ad85e60bdc15c910a814b065c07d40918122309204ec1fd093e0ca204ac527082a0a2c78f80472105024e6a1803c8123158c611408d80c209a2045cc3d0ac630ea044c8470ac62112043c00901190216478856311dd012eabc804a8107002c2f0407fa79a40b41484005a99e09e48d48005013501f60cb820480f739cc33b86aa80eb026c0c64073a72e3872038c003000202d2036c269210501ae09982cd20ed017e10e822505f9016e3d294851485015e0118d0480a7002c084404d8f92314a023c0630b8e15dc2038409090e1142022c00b00c61e94039801b266e2e9201fd3cd028900ae17b82bf058a43b48414025920e07c461b400b807e0094015800900e200f400580cb00be011406c8aaf22ee4954a94825b050a0994135910d26ce52549928af51b8653b40cb87f507960132012c071007a014c02380cb008a00fc03580251aaa200406c8d81155d00960058047008a2be2005c0cb00be00fc005802522ee495412d826b00ae00f401d86771ac6016a02bc057019600fc012917704b649541358dc3032e01b41328261008a002c0038305221a05bc6839367264a4aec0f68e352072371202bc0cb00be00fc7b58045001601c401e80572af21eaa038c02524aa09ac065805f0016019e966803a80af009415980570196017c01f806d1ed601140328067070a20142b18802804b13d4012406d804a13d401f80470196017c022800b000e04dc8bb925504b609aca769579100205bc463406b808e01144ff4047819601ac5578045007e0194023855f1c8d01ae03583070ad2032c02f800b000e05dc8bb9255056609fca06813704d60a140a0826905e20b1c097870727964c94901820b085a06042038681085e3b82035c057007e15a402280cb00ca001c182806d22ee4954159813704b609ac13894ed04d20b1c1649325023a082c05281751b6e157c0358013100901b62b480cb000e05dc8bb925505665602035c045019600fc0328668808f011c02fc0450171016e0b083110301011eb3b800a808b035c012400f8efa175c3bf400b801e032c00384c500b6217c022835d161e002c0658007060a004c68381370979011602f80cb008e01940758047082e097406580452a5607840fe81eb032e0d0c2db80d9155e54a413f85251955017e03e804680b7011c06581e30abe01949a140479966002e0658065008a002402d81cd0cee002c0238a7f18e6017c65840478196011402d81cd0cee002c0aa86e700d629dc0238caf00da072401e406d94ee014c03380d905662aba035c0cb00120114012804700d631c421e8af080d7009402d80cb008a017e0f081fd032e0d0c02f84f480cf095c885825b04ca443494081bc80bf09fc159917724aa442c12d8265037a07b4113405b8056032c0328047036501360659255009a09aca16404d8196001c0bb827f0566015c92a8707021606ac99280bd03da00f40b081fb0ce1011e065806501b22abca9482b322ee4954840804720d24dc412d826504d64d5ca4a8dc3050e065c2728cab0aaa1b12022c04500c6491a022c53d281a021a01fc083019500ee1db86b70d82146477d8702806f08cc6d6402184aa59cc038400f8196001c262800f00c614f4065801f000e05dc01b81310042379c03f83d3007500de012800f019601d4031805b0a7a007c0bb808907a6011401f81cd0cee358c84c803701b6202a01fc0cb02ee0f4c007806300b614f400f909f281a0aac01f8b7d1722024c286915305fa07dc99a81890b9a000484e83c520e21104906916d1b420212022c0cb00c6001c01dc42b28cd003e29e940d001e516a01bc0cb02ee0f4c29e8007222a340421581f7269a08ba014c55f0205003ea58804d00ce00940658007098a0c8c02d853d003e05dc01b803b07a6)) (q (ReplayFast.packedGroup 6 0x19400d85e50006002c182802900463dac6f6808880531794005818b1081008e032801b0bca002c7b58022804f002c00d804518310046002868d0016006400185e50002131413583050036019429f8011002e009c6f6808b09ce019c01e816f0109009e00d85e500161134013803d02de012a013c0670bc9005e00583050b1a37b404840118002002c00d85e502da1a2400883430139004600183050016006426280650a7e00446f6800500c6005c14590830aee011cb0b4017800609ac0bc81972b1a08e2008c5e504d600040bc819702da1a240018017004e09c400893670471009e00280190052000400181bb04fa0bec14590f4802f0d0c779832b085e46f2000c009003213140058005000613ec01480010036019400b80f90a7e009c069402d89064ce2011d483108d005e00485e50032131400580050052000400d806504d61c1c13e934500fe0beca8f828b27b202b40ba816d02aa078c3448031005e081c01e8023002e00b2018c00309f617945f881f9221d00bea2b8c3d087a2b82016c0090016070469e8207007a589c11b884304ba1f92014c2f105e609dc0364001800a014c00c84c5001200140d0800309f6002c2ea855f000203e429f8115006d009eaee800302b213ec07c82710a0e41a40188059221e123c27281490b4a178c1b1911e8003175400184fb000a002c383827d00fe0beca8f828b27b202b400095dd17e20b0c02c910f091e03f429240018bca002400281a10abe018c0b686890f4a02a449780510046000400b800d292212d40384023800613ec0029103261a107c0118363278e0254a4f80b080471794001855b2bae54ec2934019800a001c3464011a05217048de400580060014008827504de0064013864305fa44c4040401184ea09bc00180050032009c32182fd098a3bdc005825b04ca0944096802d0b5206ec01180290ab615ec9a280fb032e0044293836f0c2a13048de402d800a09bc09680030032009c321809b04ea142c03184fb1f2a00b2014c00504de09d40018019004e190c17e8265025a094412d84c51dee06ec011857b005203bc0e08d3d279e00bc0528010805f049caad4029800600140dd855b0b52179401480110a4e049c1a1836f2ab653f40654029832e06e40af86711a7a19340e082892d72419415a4023800a09bc09680030032009c321809b04ea142c01181b9005100b69c78d3f004653a401780d5006200fc25c802d00aa023c1164031801603449db853e805f000c27d84db06c60a44971851f063a3b641f980af06ed004600180630ab60044293402d816202d40249350805304b4001802329d200a40dd8cea8053018c779837307c60fc426d8fa280474b9431b40198006142c03184fd216a06bc0ed8166802b08a412f818e80233bcc1b9400380c6000c2f5400d80c6102420595430522116419f82a50145000e01a8003004e00a4031800d023e08541de8057001200642818125261a08c420f809f000a4edc6c6937520e63d4ca1e814300d63bdc0d482fd002a1e84122823b002207b412387250ea61df43bd877f0ec21d343bc873b202a18bc28b84bf050600bc25281290059003601a8005006a000c0a780350006009c014803100160c140118503001a0de429f84f7007a00ec322876f0f060a640f68259030e1e82011c03d042a0ef40f2400d806a000c0148027007a0064281944104c6096c1de8215261a103400680232d72083ca5b827503da06143d0402382720374418842f0872035c8878a18801b054c09d911303d61a24ae38e451969000e01a80570012000c002808101a2029c00696b92ced003600481392ced000e01a80571f36008c0148005027e363477b8033098a000c27584ed2a4a15ec872826f0532017c03e8190800700d402b8125276e00cc5578009098a00a46c680051f36008c031803f001a000c0098043043a02ac05a80c7045a12141e64043aa32096c037400d806a00a402b8d8d00661314004805b04de001477b813f060a4c340068cdf030e13dc021825104d217fc17c84850542073a021d3b71b1a00fc00282572a3217e4124822d0161003602b8035005236349db8033098a002402d930d04de3d4420d83050046003401f8aaf1f36002c10180051dee04fc0218e832a32017c0c884f10bf63bd406380b1216e093a021c4c504b650cc2788191008601be03780d920822a542ae8a9280df23143da8919123e026448e405b800a3e6c004825904aa435414c825b04d2547c03a820b00e6387448f855d123900ce6c6813f000a4dd400c85031ea600cca2082fd035250cca1f4057806202ca01ac0350d1900de0ca80371479014e9da8a42806b006c014c031001600a403c803500a6001c005805b00ae28c42af8a43276e4c6202dc0090016001402d855d18a1016e0058c5280a7002c0148079000e014c0028be680a7002c629800b005201e401a805302da1a2400c800717ce2684363806e80a7002c629816d0d12002ca8d8ae6806b00c40414029806200d4005802900a6001402d855d18a5016e01880350052014c0b6868902b60014013805b290a002c629806f986e5454573405b83821b6c0058c5318aa16e4095820d1df638aa029c05300163142029c00b0012307a014c00b00521784005800901d2014a02bc00b01cd00a60058be7033e01a40058029149d) (q (ReplayFast.packedGroup 5 0x2c18281dd0a7e001c0048105299a43fcaff842f098a003400d80271d66008c2c64009800e002c002853f00020954007800904ce1314008801b0032008c41b40118bca003c0048007148630345f981931065003e00380050bca004400787a5034230345f98833076a03fa007c5e50016006c00793452ced0046003800104aa002c008825f098a004c00d934503c62102009c5e5000a1e9460996768023000486a8255010e1a32003c00b000a14fc00090d504aa000c003800921fe35d41b580132206004413494bd0081004617d8edb0041001e00580050a7e000412c90d504aa000c182800700c20414aff8268801f002c61b400d8bca00143d28a430342157c7594007800e003c52196990bca00143d283b50002096414c8c0d066218642cb80bf0d7e24bc028846f02de0032007c04f000f018c00090d526ae09640ee80050bca002c00d8007007a08ac1188217077a00440078068802317940058207186d001e00d800b000e05bc60f85e50016004404584e7010900462f284c50002095412d800b037a0094abc88ea800b001400f80110006000412c81050036005c01e80690bca0ef410b801b00163fb41f24017800a007c00880190016006c00b88408033001c00d800b0012000c0008259020a17942628f6b0122078a00bc0550006000412c8005003e0044082800921aa002c031816f003a1bcc1ec948b0eaa0ae417a82dd01564d7ca908039018a3b6429382910b8e53f2008c0050022006c03440118bca006c00f800700160044629843d15cd004600090d504aa02340014005800209640018005148600442af8563034204146064011809e000412c829922fe24bc0088bf301a23ba2008c92f00aa179410c804f0002096414c8003106605bc05e8520800b000412c82990bca5214830803d085e38e402740018bca006426280050006004400b801b00ca00a41388277005a000401884f91ed62174210841d005e4d9c27280cd26e200ac17e40318002005c00d8019098a019400880050bca002c90b80bf18aa31440e58fbc805f002c4204001802e006c000808280530064000800b002e006c2f284c500ca00141358003005205d40aa81e302f233a40cb803100ba00cc0fe802f02de024a017c34302aa1b9c0e386ed108e00bc422403380160c143f187b280630004005801700360044031803107b21cba018c01700361794014816d002200140e580b9017d00be9538619064a1664a7d81b480530064005801700361314032804c802f001434640118002001400b8f73000a005c3d280110bca4bf441940178022000400c84c50006002c00d80650a7e008c00b823e8047) (ReplayFast.packedGroup 1 0x6d70006000412c8255000a142c00a4005800a0d049da4005800a000412c85e50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33447 : (runProg 6 (evenMask 217) (s33447,get4 s33447 0) p33447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h55 h74 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33447 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6776 u75 75),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u118 118),(R (R Z7186 u74 74) u75 75),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u9 Z2102 9),Z7610,(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z3156 u121 121)⟩,⟨⟨Z295,(R Z6884 u74 74),Z295,Z295⟩,⟨(R u32 Z1425 32),(R Z7272 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2329,Z7757,Z2329,Z2329⟩,Z3505⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z7008,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7363 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7090 u54 54) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z7473,Z1899,Z1899⟩,(R Z2993 u121 121),Z5726⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,(R Z7205 u74 74),Z1186,Z1186⟩,⟨Z2168,Z7649,Z2168,Z2168⟩,Z3234⟩,⟨⟨Z335,(R Z6907 u74 74),Z335,Z335⟩,⟨(R Z1489 u25 25),(R Z7294 u75 75),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2350 48),(R (R Z7790 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3620⟩,⟨⟨(R Z667 u73 73),(R (R Z7030 u54 54) u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1763,(R (R (R Z7383 u54 54) u75 75) u118 118),Z1763,Z1763⟩,Z2676,Z4743⟩,⟨⟨Z997,(R (R Z7113 u54 54) u118 118),Z997,Z997⟩,⟨Z1955,Z7502,Z1955,Z1955⟩,Z3033,(R (R (R Z6274 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z190,(R (R Z6824 u54 54) u118 118),Z190,Z190⟩,⟨(R u96 Z1236 96),(R Z7225 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,(R (R Z7668 u54 54) u118 118),Z2223,Z2223⟩,Z3322⟩,⟨⟨Z383,(R Z6925 u75 75),Z383,Z383⟩,⟨(R u96 Z1547 96),(R Z7313 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),Z7820,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3670⟩,⟨⟨Z765,(R Z7051 u74 74),Z765,Z765⟩,⟨Z1817,Z7410,Z1817,Z1817⟩,(R u55 Z2795 55),Z5030⟩,⟨⟨Z1031,Z7145,Z1031,Z1031⟩,⟨Z2007,Z7540,Z2007,Z2007⟩,Z3086,Z6738⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6860,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1337 89),(R Z7254 u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2279 112),(R (R Z7736 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3397⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6965,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1603 96),(R Z7335 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2481 112),Z3794⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7069,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1854,Z7446,Z1854,Z1854⟩,(R u49 Z2901 49),Z5332⟩,⟨⟨Z1083,(R (R Z7165 u54 54) u118 118),Z1083,Z1083⟩,⟨(R u112 Z2058 112),Z7570,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3121,(R Z6757 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u118 118),(R Z7190 u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7621,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3165⟩,⟨⟨Z299,Z6891,Z299,Z299⟩,⟨(R u96 Z1445 96),(R Z7277 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2335,(R (R Z7762 u54 54) u118 118),Z2335,Z2335⟩,Z3521⟩,⟨⟨Z622,Z7013,Z622,Z622⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7369 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2604 113),Z3866⟩,⟨⟨Z979,Z7095,Z979,Z979⟩,⟨Z1911,Z7478,Z1911,Z1911⟩,(R Z2997 u121 121),Z5795⟩⟩,⟨⟨⟨(R Z139 u75 75),Z6805,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1196 u119 119),(R Z7209 u74 74),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2184 u74 74),Z7653,(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3261 u119 119)⟩,⟨⟨Z346,(R Z6911 u74 74),Z346,Z346⟩,⟨Z1500,(R Z7299 u75 75),Z1500,Z1500⟩,⟨(R u112 Z2376 112),Z7802,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3639⟩,⟨⟨Z676,(R (R Z7037 u74 74) u75 75),Z676,Z676⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7389 u54 54) u75 75) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2680,Z4876⟩,⟨⟨Z1016,Z7129,Z1016,Z1016⟩,⟨Z1968,(R (R Z7507 u54 54) u118 118),Z1968,Z1968⟩,Z3044,(R Z6714 u74 74)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6839,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),(R Z7230 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2232,(R (R Z7673 u54 54) u118 118),Z2232,Z2232⟩,Z3339⟩,⟨⟨Z391,(R Z6930 u75 75),Z391,Z391⟩,⟨(R u96 Z1557 96),(R Z7318 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R (R Z7825 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3756⟩,⟨⟨(R Z775 u75 75),(R Z7055 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1821,(R (R Z7418 u54 54) u118 118),Z1821,Z1821⟩,(R u55 (R Z2808 u51 51) 55),Z5074⟩,⟨⟨Z1038,Z7150,Z1038,Z1038⟩,⟨Z2018,Z7545,Z2018,Z2018⟩,Z3093,Z6742⟩⟩,⟨⟨⟨Z277,(R (R Z6864 u54 54) u118 118),Z277,Z277⟩,⟨(R Z1359 u74 74),(R Z7258 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2286 112),Z7741,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3464⟩,⟨⟨(R u9 Z513 9),Z6972,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1607 96),(R Z7340 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3821⟩,⟨⟨Z926,Z7075,Z926,Z926⟩,⟨Z1859,Z7451,Z1859,Z1859⟩,Z2946,Z5381⟩,⟨⟨(R Z1093 u81 81),Z7172,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u112 Z2067 112),Z7575,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3130,(R Z6762 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6790,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u55 Z1161 55),(R Z7195 u74 74),(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2145,Z7630,Z2145,Z2145⟩,(R Z3206 u118 118)⟩,⟨⟨Z310,(R (R Z6896 u54 54) u118 118),Z310,Z310⟩,⟨(R u96 Z1452 96),(R Z7282 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,Z7770,Z2340,Z2340⟩,Z3528⟩,⟨⟨(R u9 Z631 9),(R (R Z7017 u54 54) u118 118),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1749,(R Z7374 u75 75),Z1749,Z1749⟩,(R u113 Z2617 113),Z3871⟩,⟨⟨(R Z985 u81 81),(R (R Z7102 u54 54) u118 118),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1922,Z7488,Z1922,Z1922⟩,Z3011,(R (R (R Z6213 u54 54) u74 74) u118 118)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6812,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1200 u119 119),(R Z7215 u74 74),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2200,Z7659,Z2200,Z2200⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z350,(R Z6916 u74 74),Z350,Z350⟩,⟨Z1507,(R Z7304 u75 75),Z1507,Z1507⟩,⟨(R u112 Z2386 112),Z7807,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3645⟩,⟨⟨(R Z719 u74 74),(R Z7041 u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1799,(R Z7396 u75 75),Z1799,Z1799⟩,(R u55 (R u49 Z2694 49) 55),Z4920⟩,⟨⟨Z1021,Z7134,Z1021,Z1021⟩,⟨(R Z1976 u118 118),Z7522,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z3048 u121 121),Z6724⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6843 u54 54) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1281 89),(R Z7235 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2240 u75 75),(R (R Z7679 u54 54) u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3359⟩,⟨⟨Z403,Z6940,Z403,Z403⟩,⟨(R u96 Z1561 96),(R Z7324 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),(R (R Z7835 u54 54) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7060 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,Z7425,Z1834,Z1834⟩,Z2840,Z5208⟩,⟨⟨Z1042,Z7155,Z1042,Z1042⟩,⟨(R Z2026 u119 119),Z7555,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3103,Z6747⟩⟩,⟨⟨⟨Z287,(R (R Z6869 u54 54) u118 118),Z287,Z287⟩,⟨(R u89 Z1390 89),(R Z7263 u74 74),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2309,Z7746,Z2309,Z2309⟩,Z3489⟩,⟨⟨(R u9 Z524 9),Z6981,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1643 96),(R Z7354 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2511 113),Z3825⟩,⟨⟨(R Z932 u81 81),Z7080,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1865,Z7458,Z1865,Z1865⟩,(R Z2968 u50 50),Z5547⟩,⟨⟨Z1101,(R (R Z7176 u74 74) u75 75),Z1101,Z1101⟩,⟨(R u112 Z2074 112),Z7591,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3141,(R Z6766 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1175,(R Z7200 u74 74),Z1175,Z1175⟩,⟨Z2159,Z7644,Z2159,Z2159⟩,(R u55 Z3222 55)⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6901 u74 74) u75 75),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1466,(R Z7290 u74 74),Z1466,Z1466⟩,⟨Z2345,Z7780,Z2345,Z2345⟩,Z3613⟩,⟨⟨Z654,(R (R Z7022 u54 54) u118 118),Z654,Z654⟩,⟨Z1759,(R (R (R Z7378 u54 54) u75 75) u118 118),Z1759,Z1759⟩,Z2646,Z3880⟩,⟨⟨Z990,Z7109,Z990,Z990⟩,⟨Z1929,Z7493,Z1929,Z1929⟩,(R Z3021 u51 51),(R Z6227 u74 74)⟩⟩,⟨⟨⟨Z179,Z6820,Z179,Z179⟩,⟨(R u32 Z1221 32),(R Z7220 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2209,Z7664,Z2209,Z2209⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z354,(R Z6920 u75 75),Z354,Z354⟩,⟨Z1516,(R Z7308 u75 75),Z1516,Z1516⟩,⟨(R u112 Z2390 112),Z7815,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3661⟩,⟨⟨Z724,(R Z7046 u74 74),Z724,Z724⟩,⟨Z1812,Z7402,Z1812,Z1812⟩,(R u113 Z2724 113),Z4938⟩,⟨⟨Z1025,(R (R Z7140 u54 54) u118 118),Z1025,Z1025⟩,⟨(R u55 Z1991 55),Z7529,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z3054,(R Z6731 u74 74)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6849,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7249 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2269 112),Z7686,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3388⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6945,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1599 96),(R Z7330 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R (R Z7846 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3771⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7065 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1848,Z7431,Z1848,Z1848⟩,(R (R Z2888 u118 118) u119 119),Z5260⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7160,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2030,Z7565,Z2030,Z2030⟩,Z3108,(R Z6752 u74 74)⟩⟩,⟨⟨⟨Z291,(R (R Z6877 u54 54) u118 118),Z291,Z291⟩,⟨(R u89 Z1401 89),(R (R (R Z7267 u54 54) u74 74) u118 118),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2318,Z7751,Z2318,Z2318⟩,Z3498⟩,⟨⟨Z588,Z6998,Z588,Z588⟩,⟨(R u96 Z1649 96),(R Z7359 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2550 113),Z3832⟩,⟨⟨Z941,Z7085,Z941,Z941⟩,⟨Z1871,Z7468,Z1871,Z1871⟩,Z2989,Z5562⟩,⟨⟨Z1126,(R (R Z7181 u74 74) u75 75),Z1126,Z1126⟩,⟨(R u9 Z2090 9),(R (R Z7600 u54 54) u118 118),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3151,(R Z6771 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6777 u75 75),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u118 118),(R (R Z7187 u74 74) u75 75),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2110,Z7611,Z2110,Z2110⟩,(R Z3157 u121 121)⟩,⟨⟨Z296,(R Z6885 u75 75),Z296,Z296⟩,⟨(R u32 Z1431 32),(R (R (R Z7273 u54 54) u74 74) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2332,Z7758,Z2332,Z2332⟩,Z3506⟩,⟨⟨(R Z616 u75 75),Z7009,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7364 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2558 113),Z3855⟩,⟨⟨Z967,Z7092,Z967,Z967⟩,⟨Z1900,(R (R Z7474 u54 54) u118 118),Z1900,Z1900⟩,(R Z2994 u121 121),Z5764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6801 u54 54) u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,(R Z7206 u74 74),Z1188,Z1188⟩,⟨Z2170,Z7650,Z2170,Z2170⟩,Z3249⟩,⟨⟨Z336,(R Z6908 u74 74),Z336,Z336⟩,⟨(R u89 Z1497 89),(R Z7295 u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2359 48),Z7797,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3632⟩,⟨⟨(R Z669 u73 73),Z7034,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1765,(R Z7385 u75 75),Z1765,Z1765⟩,Z2677,Z4785⟩,⟨⟨Z999,Z7116,Z999,Z999⟩,⟨Z1957,Z7503,Z1957,Z1957⟩,Z3034,(R (R (R Z6276 u54 54) u75 75) u118 118)⟩⟩,⟨⟨⟨Z191,Z6826,Z191,Z191⟩,⟨(R u96 Z1238 96),(R Z7226 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2226,Z7670,Z2226,Z2226⟩,Z3326⟩,⟨⟨Z385,(R Z6926 u75 75),Z385,Z385⟩,⟨(R u96 Z1548 96),(R Z7314 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z7821,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3708⟩,⟨⟨(R Z771 u75 75),(R Z7052 u74 74),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1818,Z7411,Z1818,Z1818⟩,(R u55 Z2796 55),Z5059⟩,⟨⟨Z1034,Z7146,Z1034,Z1034⟩,⟨Z2010,(R (R Z7541 u54 54) u118 118),Z2010,Z2010⟩,Z3087,Z6739⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6861,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1338 89),(R Z7255 u74 74),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2280 112),Z7738,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3433⟩,⟨⟨(R u9 Z463 9),(R (R Z6966 u54 54) u118 118),(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1604 96),(R Z7336 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2483 112),Z3799⟩,⟨⟨Z920,Z7070,Z920,Z920⟩,⟨Z1856,Z7447,Z1856,Z1856⟩,(R u49 Z2904 49),Z5334⟩,⟨⟨(R Z1089 u81 81),(R (R Z7166 u54 54) u118 118),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u112 Z2061 112),Z7571,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3124,(R Z6758 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R Z7192 u74 74),Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u121 121),Z7622,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3184 u54 54)⟩,⟨⟨Z300,Z6893,Z300,Z300⟩,⟨(R u96 Z1446 96),(R (R (R Z7278 u54 54) u74 74) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2336,Z7766,Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u9 Z624 9),Z7014,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7370 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2605 113),Z3868⟩,⟨⟨Z980,Z7097,Z980,Z980⟩,⟨Z1918,(R (R Z7481 u54 54) u118 118),Z1918,Z1918⟩,Z2999,Z5869⟩⟩,⟨⟨⟨Z141,Z6806,Z141,Z141⟩,⟨(R Z1197 u119 119),(R (R (R Z7210 u54 54) u74 74) u118 118),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2185 u74 74),Z7654,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3262 u119 119)⟩,⟨⟨Z347,(R (R (R Z6912 u54 54) u74 74) u118 118),Z347,Z347⟩,⟨(R u89 Z1503 89),(R Z7300 u75 75),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2377 112),(R (R Z7803 u54 54) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3641⟩,⟨⟨Z705,(R Z7038 u74 74),Z705,Z705⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7390 u54 54) u75 75) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2681,Z4888⟩,⟨⟨Z1017,Z7130,Z1017,Z1017⟩,⟨(R Z1971 u118 118),Z7509,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3045,(R Z6715 u75 75)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6840,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),(R Z7231 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2237 u75 75),Z7675,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3351⟩,⟨⟨Z392,(R Z6931 u75 75),Z392,Z392⟩,⟨(R u96 Z1558 96),(R Z7319 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),(R (R Z7826 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7056 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z7421,Z1822,Z1822⟩,(R u55 (R Z2809 u51 51) 55),Z5088⟩,⟨⟨Z1039,Z7151,Z1039,Z1039⟩,⟨Z2021,(R (R Z7547 u54 54) u118 118),Z2021,Z2021⟩,Z3098,(R (R Z6743 u54 54) u118 118)⟩⟩,⟨⟨⟨Z283,Z6866,Z283,Z283⟩,⟨Z1360,(R Z7259 u74 74),Z1360,Z1360⟩,⟨(R u112 Z2287 112),Z7742,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3465⟩,⟨⟨(R u9 Z515 9),(R (R Z6977 u54 54) u118 118),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1608 96),(R Z7341 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2506 113),Z3822⟩,⟨⟨Z927,Z7076,Z927,Z927⟩,⟨Z1860,Z7452,Z1860,Z1860⟩,Z2950,Z5426⟩,⟨⟨(R Z1094 u81 81),(R (R Z7173 u74 74) u75 75),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u112 Z2070 112),Z7576,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3131,(R Z6763 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6791,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u55 Z1163 55),(R Z7196 u74 74),(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2150,Z7631,Z2150,Z2150⟩,(R Z3208 u118 118)⟩,⟨⟨Z320,Z6898,Z320,Z320⟩,⟨(R u96 Z1456 96),(R (R (R Z7284 u54 54) u74 74) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2341,(R (R Z7771 u54 54) u118 118),Z2341,Z2341⟩,Z3533⟩,⟨⟨(R u9 Z637 9),Z7019,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1751,(R Z7375 u75 75),Z1751,Z1751⟩,(R Z2626 u119 119),Z3872⟩,⟨⟨(R Z986 u81 81),Z7105,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1923,Z7489,Z1923,Z1923⟩,Z3012,(R (R (R Z6214 u54 54) u74 74) u118 118)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6813 u54 54) u118 118),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1212 32),(R Z7217 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2203,Z7660,Z2203,Z2203⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z351,(R Z6917 u75 75),Z351,Z351⟩,⟨(R u89 Z1509 89),(R Z7305 u75 75),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2387 112),(R (R Z7809 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3647⟩,⟨⟨(R Z720 u74 74),(R Z7043 u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1800,(R Z7397 u75 75),Z1800,Z1800⟩,(R u49 Z2698 49),Z4923⟩,⟨⟨Z1022,Z7135,Z1022,Z1022⟩,⟨Z1977,Z7523,Z1977,Z1977⟩,(R Z3049 u121 121),Z6725⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6846,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7236 u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2241 u75 75),(R (R Z7680 u54 54) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3378⟩,⟨⟨Z404,(R (R Z6941 u54 54) u118 118),Z404,Z404⟩,⟨(R u32 Z1574 32),(R Z7326 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),(R (R Z7836 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3765⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7061 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,Z7427,Z1845,Z1845⟩,(R Z2866 u54 54),Z5227⟩,⟨⟨Z1044,Z7156,Z1044,Z1044⟩,⟨(R Z2027 u119 119),Z7556,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3104,(R (R Z6748 u74 74) u75 75)⟩⟩,⟨⟨⟨Z288,Z6871,Z288,Z288⟩,⟨Z1395,(R Z7264 u74 74),Z1395,Z1395⟩,⟨Z2312,Z7747,Z2312,Z2312⟩,Z3491⟩,⟨⟨(R u9 Z525 9),Z6992,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1644 96),(R Z7355 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2513 113),Z3826⟩,⟨⟨(R Z933 u81 81),Z7081,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1866,Z7459,Z1866,Z1866⟩,(R Z2970 u50 50),Z5550⟩,⟨⟨(R Z1121 u54 54),(R (R Z7178 u74 74) u75 75),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2076 112),(R (R Z7592 u54 54) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3145,(R Z6767 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z6796,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1177,(R Z7201 u74 74),Z1177,Z1177⟩,⟨Z2164,Z7645,Z2164,Z2164⟩,(R u55 Z3225 55)⟩,⟨⟨Z329,(R Z6902 u74 74),Z329,Z329⟩,⟨Z1476,(R Z7291 u74 74),Z1476,Z1476⟩,⟨Z2346,Z7781,Z2346,Z2346⟩,Z3615⟩,⟨⟨Z660,Z7026,Z660,Z660⟩,⟨Z1760,(R Z7380 u75 75),Z1760,Z1760⟩,Z2648,Z3881⟩,⟨⟨Z991,Z7110,Z991,Z991⟩,⟨Z1931,(R (R Z7496 u54 54) u118 118),Z1931,Z1931⟩,(R Z3023 u51 51),(R Z6237 u75 75)⟩⟩,⟨⟨⟨Z180,Z6821,Z180,Z180⟩,⟨(R u96 Z1229 96),(R Z7221 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2212,Z7665,Z2212,Z2212⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z379,(R Z6922 u75 75),Z379,Z379⟩,⟨(R u32 Z1521 32),(R Z7310 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,Z7816,Z2401,Z2401⟩,Z3663⟩,⟨⟨Z735,(R Z7047 u74 74),Z735,Z735⟩,⟨Z1813,Z7404,Z1813,Z1813⟩,(R u113 Z2725 113),Z4971⟩,⟨⟨Z1027,Z7142,Z1027,Z1027⟩,⟨(R u55 Z1993 55),Z7530,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3055,(R Z6732 u75 75)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6855,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z7250 u74 74),Z1307,Z1307⟩,⟨(R u112 Z2273 112),Z7687,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3390⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6946,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1600 96),(R Z7331 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R (R Z7847 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3773⟩,⟨⟨Z883,(R Z7066 u75 75),Z883,Z883⟩,⟨Z1850,Z7432,Z1850,Z1850⟩,(R (R Z2890 u118 118) u119 119),Z5285⟩,⟨⟨Z1070,Z7161,Z1070,Z1070⟩,⟨(R u48 Z2038 48),Z7566,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3109,(R Z6754 u74 74)⟩⟩,⟨⟨⟨Z292,Z6881,Z292,Z292⟩,⟨Z1404,(R Z7269 u74 74),Z1404,Z1404⟩,⟨Z2326,Z7752,Z2326,Z2326⟩,Z3500⟩,⟨⟨Z591,Z7000,Z591,Z591⟩,⟨(R u96 Z1652 96),(R Z7360 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2551 113),Z3842⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7086,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7469 u54 54) u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2990,Z5563⟩,⟨⟨Z1127,(R (R Z7182 u74 74) u75 75),Z1127,Z1127⟩,⟨(R u9 Z2093 9),Z7606,(R u9 Z2093 9),(R u9 Z2093 9)⟩,(R Z3152 u121 121),(R Z6772 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6778 u75 75),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u118 118),(R Z7188 u74 74),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z2130 u121 121),(R (R Z7613 u54 54) u118 118),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3158⟩,⟨⟨Z297,Z6886,Z297,Z297⟩,⟨(R u96 Z1440 96),(R Z7275 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2333,(R (R Z7760 u54 54) u118 118),Z2333,Z2333⟩,Z3517⟩,⟨⟨Z618,Z7010,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7365 u54 54) u75 75) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2574 u118 118),Z3856⟩,⟨⟨Z969,Z7093,Z969,Z969⟩,⟨Z1901,Z7476,Z1901,Z1901⟩,(R Z2995 u121 121),Z5767⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6803,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,(R Z7207 u74 74),Z1191,Z1191⟩,⟨Z2176,Z7651,Z2176,Z2176⟩,(R Z3258 u119 119)⟩,⟨⟨Z343,(R Z6909 u74 74),Z343,Z343⟩,⟨(R u89 Z1498 89),(R Z7297 u75 75),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2364 48),(R (R Z7798 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3633⟩,⟨⟨(R Z670 u73 73),Z7035,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1770,(R Z7386 u75 75),Z1770,Z1770⟩,Z2678,Z4818⟩,⟨⟨Z1005,Z7117,Z1005,Z1005⟩,⟨Z1959,Z7504,Z1959,Z1959⟩,Z3035,Z6417⟩⟩,⟨⟨⟨Z192,Z6827,Z192,Z192⟩,⟨(R u96 Z1241 96),(R Z7228 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2227,Z7671,Z2227,Z2227⟩,Z3328⟩,⟨⟨Z386,(R (R (R Z6927 u54 54) u75 75) u118 118),Z386,Z386⟩,⟨(R u96 Z1549 96),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),Z7822,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3719⟩,⟨⟨(R Z773 u75 75),(R Z7053 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1819,Z7413,Z1819,Z1819⟩,(R u55 Z2797 55),Z5062⟩,⟨⟨Z1036,(R (R Z7147 u54 54) u118 118),Z1036,Z1036⟩,⟨Z2014,Z7543,Z2014,Z2014⟩,Z3088,Z6740⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6862,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1340 89),(R Z7256 u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2281 112),Z7739,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3434⟩,⟨⟨(R u9 Z469 9),Z6968,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1605 96),(R Z7337 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2487 112),Z3800⟩,⟨⟨Z923,Z7072,Z923,Z923⟩,⟨Z1857,(R (R Z7448 u54 54) u118 118),Z1857,Z1857⟩,(R u49 Z2907 49),Z5337⟩,⟨⟨(R Z1090 u81 81),Z7170,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u112 Z2064 112),Z7572,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3126,(R (R (R Z6759 u54 54) u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z6787,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u55 Z1152 55),(R Z7193 u74 74),(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2136,(R (R Z7625 u54 54) u118 118),Z2136,Z2136⟩,Z3191⟩,⟨⟨Z308,Z6894,Z308,Z308⟩,⟨(R u96 Z1450 96),(R Z7280 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2338,Z7767,Z2338,Z2338⟩,Z3525⟩,⟨⟨(R u9 Z625 9),Z7015,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7371 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2615 113),Z3869⟩,⟨⟨(R Z983 u81 81),Z7098,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1919,(R (R Z7482 u54 54) u118 118),Z1919,Z1919⟩,Z3000,Z6049⟩⟩,⟨⟨⟨Z159,Z6808,Z159,Z159⟩,⟨(R Z1198 u119 119),(R Z7213 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2188 u74 74),(R (R Z7655 u54 54) u118 118),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z348,(R Z6914 u74 74),Z348,Z348⟩,⟨(R u89 Z1504 89),(R Z7301 u75 75),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2378 112),Z7805,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3642⟩,⟨⟨Z706,(R Z7039 u74 74),Z706,Z706⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7391 u54 54) u75 75) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u55 (R u49 Z2692 49) 55),Z4916⟩,⟨⟨Z1018,Z7131,Z1018,Z1018⟩,⟨Z1972,Z7510,Z1972,Z1972⟩,(R Z3046 u121 121),Z6716⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6841,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1247 96),(R Z7232 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2238 u75 75),Z7676,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3352⟩,⟨⟨Z398,Z6937,Z398,Z398⟩,⟨(R u96 Z1559 96),(R Z7320 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),Z7832,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7058 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,Z7422,Z1828,Z1828⟩,(R u55 (R Z2810 u51 51) 55),Z5107⟩,⟨⟨Z1040,Z7152,Z1040,Z1040⟩,⟨(R Z2024 u119 119),Z7551,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3099,Z6745⟩⟩,⟨⟨⟨Z285,Z6867,Z285,Z285⟩,⟨Z1380,(R (R (R Z7260 u54 54) u74 74) u118 118),Z1380,Z1380⟩,⟨Z2292,(R (R Z7743 u54 54) u118 118),Z2292,Z2292⟩,Z3467⟩,⟨⟨(R u9 Z516 9),Z6979,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1624,(R Z7342 u75 75),Z1624,Z1624⟩,(R u113 Z2507 113),Z3823⟩,⟨⟨(R Z930 u81 81),(R (R Z7077 u54 54) u118 118),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1863,Z7454,Z1863,Z1863⟩,Z2956,Z5482⟩,⟨⟨Z1095,(R (R Z7174 u74 74) u75 75),Z1095,Z1095⟩,⟨(R u112 Z2071 112),Z7577,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3133,(R Z6764 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u55 Z1164 55),(R (R (R Z7197 u54 54) u74 74) u118 118),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2151,Z7632,Z2151,Z2151⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z6899,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),(R (R (R Z7285 u54 54) u74 74) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2343,Z7776,Z2343,Z2343⟩,Z3594⟩,⟨⟨Z647,Z7020,Z647,Z647⟩,⟨Z1752,(R Z7376 u75 75),Z1752,Z1752⟩,Z2628,Z3874⟩,⟨⟨(R Z988 u81 81),Z7106,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,Z7491,Z1924,Z1924⟩,Z3015,(R (R (R Z6216 u54 54) u74 74) u118 118)⟩⟩,⟨⟨⟨Z173,Z6815,Z173,Z173⟩,⟨(R u32 Z1215 32),(R Z7218 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,Z7661,Z2204,Z2204⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z352,(R Z6918 u75 75),Z352,Z352⟩,⟨(R u89 Z1510 89),(R Z7306 u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2388 112),(R (R Z7810 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3649⟩,⟨⟨Z721,(R Z7044 u74 74),Z721,Z721⟩,⟨Z1808,Z7398,Z1808,Z1808⟩,(R u49 Z2699 49),Z4925⟩,⟨⟨Z1023,Z7136,Z1023,Z1023⟩,⟨(R u55 Z1989 55),Z7525,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z3051 u121 121),(R (R Z6726 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7237 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2255 48),(R (R Z7681 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3384⟩,⟨⟨Z405,Z6943,Z405,Z405⟩,⟨(R u32 Z1575 32),(R (R (R Z7327 u54 54) u75 75) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2471 48),Z7840,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3767⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7062 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z7428,Z1846,Z1846⟩,Z2885,Z5228⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z7157,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z2028 u119 119),(R (R Z7560 u54 54) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3105,(R Z6750 u74 74)⟩⟩,⟨⟨⟨Z289,Z6872,Z289,Z289⟩,⟨(R u89 Z1397 89),(R Z7265 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2313,Z7748,Z2313,Z2313⟩,Z3495⟩,⟨⟨(R u9 Z528 9),Z6993,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1645 96),(R Z7356 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2516 113),Z3829⟩,⟨⟨(R Z934 u81 81),Z7082,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1869,Z7460,Z1869,Z1869⟩,(R Z2971 u50 50),Z5559⟩,⟨⟨Z1122,(R (R Z7179 u74 74) u75 75),Z1122,Z1122⟩,⟨Z2083,Z7595,Z2083,Z2083⟩,Z3146,(R Z6769 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z6797,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,(R Z7202 u74 74),Z1180,Z1180⟩,⟨Z2165,Z7646,Z2165,Z2165⟩,(R u55 Z3226 55)⟩,⟨⟨Z330,(R Z6903 u74 74),Z330,Z330⟩,⟨Z1481,(R Z7292 u74 74),Z1481,Z1481⟩,⟨Z2347,Z7785,Z2347,Z2347⟩,Z3617⟩,⟨⟨(R Z665 u73 73),(R (R Z7028 u54 54) u118 118),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1761,(R Z7381 u75 75),Z1761,Z1761⟩,(R (R Z2652 u50 50) u51 51),Z4734⟩,⟨⟨Z992,Z7111,Z992,Z992⟩,⟨Z1951,Z7499,Z1951,Z1951⟩,(R Z3025 u51 51),(R Z6239 u75 75)⟩⟩,⟨⟨⟨Z188,Z6822,Z188,Z188⟩,⟨(R u96 Z1232 96),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2217,Z7666,Z2217,Z2217⟩,Z3318⟩,⟨⟨Z380,(R Z6923 u75 75),Z380,Z380⟩,⟨(R u32 Z1523 32),(R Z7311 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),Z7817,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3665⟩,⟨⟨Z741,(R (R (R Z7048 u54 54) u74 74) u118 118),Z741,Z741⟩,⟨Z1814,(R (R Z7406 u54 54) u118 118),Z1814,Z1814⟩,(R u113 Z2726 113),Z4973⟩,⟨⟨Z1028,Z7143,Z1028,Z1028⟩,⟨(R u55 Z1996 55),(R (R Z7534 u54 54) u118 118),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3080,Z6734⟩⟩,⟨⟨⟨Z247,Z6857,Z247,Z247⟩,⟨Z1327,(R Z7251 u74 74),Z1327,Z1327⟩,⟨(R u112 Z2274 112),Z7734,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3394⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z6947,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1601 96),(R Z7333 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R (R Z7848 u54 54) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3774⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7067 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1851,Z7433,Z1851,Z1851⟩,(R u49 Z2895 49),Z5313⟩,⟨⟨Z1071,Z7162,Z1071,Z1071⟩,⟨(R u48 Z2048 48),Z7568,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3117,(R Z6755 u74 74)⟩⟩,⟨⟨⟨Z293,Z6882,Z293,Z293⟩,⟨(R Z1411 u75 75),(R Z7270 u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2327,Z7753,Z2327,Z2327⟩,Z3501⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R (R Z7004 u54 54) u118 118),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1658 96),(R Z7361 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2552 113),Z3843⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7087,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7471,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2991,Z5564⟩,⟨⟨Z1133,(R (R (R (R Z7183 u54 54) u74 74) u75 75) u118 118),Z1133,Z1133⟩,⟨(R u9 Z2096 9),(R (R Z7607 u54 54) u118 118),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R Z3153 u121 121),(R Z6773 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z6781,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1146 u118 118),(R Z7189 u74 74),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7618 u54 54) u118 118),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3164⟩,⟨⟨Z298,Z6889,Z298,Z298⟩,⟨(R u96 Z1444 96),(R Z7276 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2334,(R (R Z7761 u54 54) u118 118),Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u9 Z619 9),(R (R Z7011 u54 54) u118 118),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1712,(R Z7367 u75 75),Z1712,Z1712⟩,(R u113 Z2603 113),Z3861⟩,⟨⟨Z971,Z7094,Z971,Z971⟩,⟨Z1905,Z7477,Z1905,Z1905⟩,(R Z2996 u121 121),Z5785⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6804,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,(R Z7208 u74 74),Z1195,Z1195⟩,⟨Z2179,Z7652,Z2179,Z2179⟩,(R Z3259 u119 119)⟩,⟨⟨Z344,(R Z6910 u74 74),Z344,Z344⟩,⟨(R u89 Z1499 89),(R Z7298 u75 75),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2375 112),Z7801,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3635⟩,⟨⟨Z671,Z7036,Z671,Z671⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7387 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2679,Z4819⟩,⟨⟨Z1009,Z7128,Z1009,Z1009⟩,⟨Z1963,Z7506,Z1963,Z1963⟩,Z3042,Z6713⟩⟩,⟨⟨⟨Z193,Z6828,Z193,Z193⟩,⟨(R u96 Z1242 96),(R Z7229 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2229,Z7672,Z2229,Z2229⟩,Z3335⟩,⟨⟨Z389,(R Z6929 u75 75),Z389,Z389⟩,⟨(R u96 Z1556 96),(R Z7317 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R (R Z7824 u54 54) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3741⟩,⟨⟨Z774,(R Z7054 u75 75),Z774,Z774⟩,⟨Z1820,Z7414,Z1820,Z1820⟩,(R u55 Z2807 55),Z5065⟩,⟨⟨Z1037,Z7149,Z1037,Z1037⟩,⟨Z2016,Z7544,Z2016,Z2016⟩,Z3092,Z6741⟩⟩,⟨⟨⟨Z276,Z6863,Z276,Z276⟩,⟨(R u89 Z1342 89),(R Z7257 u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2285 112),Z7740,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3460⟩,⟨⟨Z475,Z6970,Z475,Z475⟩,⟨(R u96 Z1606 96),(R (R (R Z7338 u54 54) u75 75) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2499 49),Z3820⟩,⟨⟨Z924,Z7073,Z924,Z924⟩,⟨Z1858,Z7450,Z1858,Z1858⟩,(R u49 Z2910 49),Z5339⟩,⟨⟨(R Z1091 u81 81),Z7171,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u112 Z2065 112),(R (R Z7573 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3127,(R Z6761 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6788 u54 54) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,(R Z7194 u74 74),Z1160,Z1160⟩,⟨Z2144,(R (R Z7626 u54 54) u118 118),Z2144,Z2144⟩,(R Z3205 u118 118)⟩,⟨⟨Z309,Z6895,Z309,Z309⟩,⟨(R u96 Z1451 96),(R Z7281 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2339,Z7768,Z2339,Z2339⟩,Z3527⟩,⟨⟨(R u9 Z630 9),Z7016,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7372 u54 54) u75 75) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2616 113),Z3870⟩,⟨⟨(R Z984 u81 81),Z7099,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1920,Z7487,Z1920,Z1920⟩,Z3003,Z6051⟩⟩,⟨⟨⟨Z160,Z6810,Z160,Z160⟩,⟨(R Z1199 u119 119),(R Z7214 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2189,Z7657,Z2189,Z2189⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z349,(R Z6915 u74 74),Z349,Z349⟩,⟨(R u89 Z1505 89),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2385 112),Z7806,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3644⟩,⟨⟨Z707,(R Z7040 u74 74),Z707,Z707⟩,⟨Z1796,(R Z7395 u75 75),Z1796,Z1796⟩,(R u55 (R u49 Z2693 49) 55),Z4919⟩,⟨⟨Z1019,(R (R Z7132 u54 54) u118 118),Z1019,Z1019⟩,⟨(R Z1974 u118 118),Z7511,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3047 u121 121),Z6722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1250,(R (R (R Z7233 u54 54) u74 74) u118 118),Z1250,Z1250⟩,⟨(R Z2239 u75 75),Z7677,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3357⟩,⟨⟨Z401,Z6939,Z401,Z401⟩,⟨(R u96 Z1560 96),(R Z7322 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),(R (R Z7834 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7059 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1832,Z7424,Z1832,Z1832⟩,(R u55 (R Z2813 u51 51) 55),Z5140⟩,⟨⟨Z1041,(R (R Z7153 u54 54) u118 118),Z1041,Z1041⟩,⟨Z2025,(R (R Z7552 u54 54) u118 118),Z2025,Z2025⟩,Z3101,Z6746⟩⟩,⟨⟨⟨Z286,Z6868,Z286,Z286⟩,⟨(R u89 Z1388 89),(R Z7262 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2295,Z7745,Z2295,Z2295⟩,Z3488⟩,⟨⟨Z519,Z6980,Z519,Z519⟩,⟨(R u32 Z1642 32),(R Z7353 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2509 113),Z3824⟩,⟨⟨(R Z931 u81 81),Z7079,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1864,(R (R Z7456 u54 54) u118 118),Z1864,Z1864⟩,Z2962,Z5543⟩,⟨⟨Z1100,(R (R Z7175 u74 74) u75 75),Z1100,Z1100⟩,⟨(R u112 Z2073 112),Z7589,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3135,(R Z6765 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u55 Z1167 55),(R Z7199 u74 74),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2156,Z7643,Z2156,Z2156⟩,Z3211⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6900,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),(R (R (R Z7286 u54 54) u74 74) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,(R (R Z7777 u54 54) u118 118),Z2344,Z2344⟩,Z3595⟩,⟨⟨Z648,Z7021,Z648,Z648⟩,⟨Z1756,(R Z7377 u75 75),Z1756,Z1756⟩,Z2645,Z3875⟩,⟨⟨Z989,Z7108,Z989,Z989⟩,⟨Z1925,Z7492,Z1925,Z1925⟩,(R Z3020 u51 51),(R Z6225 u74 74)⟩⟩,⟨⟨⟨Z174,Z6819,Z174,Z174⟩,⟨(R u32 Z1219 32),(R Z7219 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R (R Z7662 u54 54) u118 118),Z2205,Z2205⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z353,(R Z6919 u75 75),Z353,Z353⟩,⟨(R u89 Z1511 89),(R Z7307 u75 75),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2389 112),(R (R Z7811 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3651⟩,⟨⟨(R Z723 u74 74),(R Z7045 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1809,Z7399,Z1809,Z1809⟩,(R u49 Z2700 49),Z4929⟩,⟨⟨Z1024,Z7139,Z1024,Z1024⟩,⟨Z1990,Z7528,Z1990,Z1990⟩,Z3052,Z6730⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6848,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7248 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2260 48),Z7685,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3385⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z6944,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1582 32),(R Z7329 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),Z7841,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1847,(R (R Z7429 u54 54) u118 118),Z1847,Z1847⟩,(R (R Z2887 u118 118) u119 119),Z5234⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7158 u54 54) u118 118),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z2029 u119 119),Z7564,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3106,(R Z6751 u74 74)⟩⟩,⟨⟨⟨Z290,Z6873,Z290,Z290⟩,⟨(R u89 Z1399 89),(R Z7266 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2315,(R (R Z7749 u54 54) u118 118),Z2315,Z2315⟩,Z3496⟩,⟨⟨Z567,Z6994,Z567,Z567⟩,⟨(R u96 Z1648 96),(R (R (R Z7357 u54 54) u75 75) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3830⟩,⟨⟨Z936,Z7083,Z936,Z936⟩,⟨Z1870,Z7467,Z1870,Z1870⟩,Z2988,Z5560⟩,⟨⟨Z1124,(R (R Z7180 u74 74) u75 75),Z1124,Z1124⟩,⟨Z2086,Z7596,Z2086,Z2086⟩,Z3147,(R Z6770 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6798,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1185,(R Z7203 u74 74),Z1185,Z1185⟩,⟨Z2167,(R (R Z7647 u54 54) u118 118),Z2167,Z2167⟩,(R u55 Z3229 55)⟩,⟨⟨Z333,(R Z6904 u74 74),Z333,Z333⟩,⟨Z1486,(R Z7293 u75 75),Z1486,Z1486⟩,⟨Z2348,(R (R Z7789 u54 54) u118 118),Z2348,Z2348⟩,Z3619⟩,⟨⟨(R Z666 u73 73),(R (R Z7029 u54 54) u118 118),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1762,(R Z7382 u75 75),Z1762,Z1762⟩,Z2675,Z4737⟩,⟨⟨Z993,Z7112,Z993,Z993⟩,⟨Z1954,Z7500,Z1954,Z1954⟩,Z3031,(R Z6243 u75 75)⟩⟩,⟨⟨⟨Z189,Z6823,Z189,Z189⟩,⟨(R u96 Z1235 96),(R Z7224 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2218,Z7667,Z2218,Z2218⟩,Z3320⟩,⟨⟨Z382,(R Z6924 u75 75),Z382,Z382⟩,⟨(R u96 Z1546 96),(R Z7312 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),(R (R Z7818 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3668⟩,⟨⟨Z747,(R Z7050 u74 74),Z747,Z747⟩,⟨Z1815,Z7409,Z1815,Z1815⟩,(R (R Z2731 u118 118) u119 119),Z4978⟩,⟨⟨Z1029,Z7144,Z1029,Z1029⟩,⟨Z2004,Z7538,Z2004,Z2004⟩,Z3081,Z6736⟩⟩,⟨⟨⟨Z261,(R (R Z6858 u54 54) u118 118),Z261,Z261⟩,⟨(R u89 Z1335 89),(R (R (R Z7252 u54 54) u74 74) u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2275 112),Z7735,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3395⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z6958,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1602 96),(R Z7334 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2478 112),Z3793⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7068,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1852,Z7444,Z1852,Z1852⟩,(R u49 Z2898 49),Z5330⟩,⟨⟨Z1082,(R (R Z7164 u54 54) u118 118),Z1082,Z1082⟩,⟨(R u48 Z2050 48),Z7569,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3118,(R Z6756 u74 74)⟩⟩,⟨⟨⟨Z294,Z6883,Z294,Z294⟩,⟨Z1413,(R Z7271 u74 74),Z1413,Z1413⟩,⟨Z2328,(R (R Z7754 u54 54) u118 118),Z2328,Z2328⟩,Z3503⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z7006,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7362 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2556 113),Z3852⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7089,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7472,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2992,Z5565⟩,⟨⟨Z1138,(R (R Z7185 u74 74) u75 75),Z1138,Z1138⟩,⟨(R u9 Z2099 9),Z7609,(R u9 Z2099 9),(R u9 Z2099 9)⟩,(R Z3154 u121 121),(R (R (R Z6774 u54 54) u75 75) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33447 ok33447)
